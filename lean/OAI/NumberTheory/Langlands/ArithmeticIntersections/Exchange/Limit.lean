module

import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Exchange.Maps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Exchange.Deriv
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Exchange rank limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Exchange

open CategoryTheory.Langlands

open scoped Ac

/-!
## Rank gain at a fresh position

We put the new position at the right by conjugation; this gives a triangular
block matrix (`block`), whose powers have off-diagonal governed by `deriv`.
We detect three contributions to rank: the two diagonal ranks, and an
off-diagonal contribution from kernel to cokernel.
-/

section

open bip

variable {C : Ac} [Tensor C] {B X Y W : C}

local notation "sw" x:arg y:arg z:arg => IsoA.hom (tSwapRight x y z)

private def block (i : Mor Y X) (x : Mor W W) (D : Mor (W ⊗ₒ Y) (W ⊗ₒ Y)) :
    Mor (W ⊗ₒ bip X Y) (W ⊗ₒ bip X Y) :=
  x ▷ₐ bip X Y + W ◁ₐ snd ≫ₐ D ≫ₐ W ◁ₐ (i ≫ₐ inl)

theorem slide {A U V Z : C} (f : Mor A U) (g : Mor V Z) :
    f ▷ₐ V ≫ₐ U ◁ₐ g = A ◁ₐ g ≫ₐ f ▷ₐ Z := by
  rw [wr_seq_wl, wl_seq_wr]

private theorem block_seq (i : Mor Y X)
    (x z : Mor W W) (D E : Mor (W ⊗ₒ Y) (W ⊗ₒ Y)) :
    block i x D ≫ₐ block i z E =
      block i (x ≫ₐ z) (D ≫ₐ z ▷ₐ Y + x ▷ₐ Y ≫ₐ E) := by
  unfold block
  rw [Mor.add_seq, Mor.seq_add, Mor.seq_add]
  simp only [Mor.seq_assoc, Mor.add_seq, Mor.seq_add]
  rw [← raₐ% wl_seq]
  simp only [Mor.seq_assoc, inl_snd, Mor.seq_zero, tMap_zero, Mor.zero_seq, add_zero]
  rw [wr_seq, add_assoc, add_right_inj]
  rw [add_comm, ← slide, raₐ% slide]

private theorem nat₃ (B Y : C) {S T : C} (f : Mor S T) :
    (B ⊗ₒ Y) ◁ₐ f ≫ₐ sw B Y T = sw B Y S ≫ₐ (B ◁ₐ f) ▷ₐ Y := by
  simpa only [tMap_aid] using tSwapRight_nat (aid B) (aid Y) f

private theorem rotate (i : Mor Y X) (e : Mor (B ⊗ₒ X) (B ⊗ₒ Y)) :
    sw B Y (bip X Y) ≫ₐ run i (grow e) =
      block i (run i e) (sw B Y Y) ≫ₐ sw B Y (bip X Y) := by
  have n : (B ◁ₐ i) ▷ₐ (bip X Y) ≫ₐ sw B X (bip X Y) =
      sw B Y (bip X Y) ≫ₐ (B ⊗ₒ bip X Y) ◁ₐ i := by
    simpa only [tMap_aid] using tSwapRight_nat (aid B) i (aid (bip X Y))
  unfold run grow block
  rw [← raₐ% n]
  simp only [Mor.seq_add, Mor.add_seq, Mor.seq_assoc]
  unfold carry fresh
  rw [raₐ% tSwapRight_invol]
  rw [wr_seq, Mor.seq_assoc, ← raₐ% nat₃, raₐ% tSwapRight_invol, nat₃,
    raₐ% tSwapRight_invol, raₐ% slide, wl_seq, wr_seq]

private theorem rotate_pow (i : Mor Y X) (e : Mor (B ⊗ₒ X) (B ⊗ₒ Y)) (k : ℕ) :
    sw B Y (bip X Y) ≫ₐ (run i (grow e) ^ (k+1)) =
      block i (run i e ^ (k+1)) (deriv (run i e) k) ≫ₐ sw B Y (bip X Y) := by
  induction k with
  | zero => rw [pow_one, pow_one, deriv, rotate]
  | succ k ih =>
      rw [pow_step, raₐ% ih, rotate, ← Mor.seq_assoc, block_seq, deriv, ← pow_step]

variable [Abel C] [Measured C] [TensorMeasured C]
local notation "r" => Length.rk (len C)

private theorem block_gain (i : Mor Y X) (hi : i.Monic) (x : Mor W W)
    (D : Mor (W ⊗ₒ Y) (W ⊗ₒ Y)) :
    len C (bip X Y) * r x + r (x.ker.incl ▷ₐ Y ≫ₐ D ≫ₐ x.range.proj ▷ₐ Y) ≤
      r (block i x D) := by
  let a : Mor _ (W ⊗ₒ bip X Y) := W ◁ₐ inl
  let b : Mor _ (W ⊗ₒ bip X Y) := x.ker.incl ▷ₐ Y ≫ₐ W ◁ₐ inr
  let p : Mor (W ⊗ₒ bip X Y) _ := W ◁ₐ snd
  let q := x.range.proj ▷ₐ bip X Y
  let f := block i x D
  have z : x.ker.incl ≫ₐ x = 0 := Mor.le_ker_iff.mp le_rfl
  have z' : x ≫ₐ x.range.proj = 0 := by rw [← Mor.range_le_ker_iff, Sb.ker_proj]
  have af : a ≫ₐ f = x ▷ₐ X ≫ₐ W ◁ₐ inl := by
    unfold a f block
    rw [Mor.seq_add, ← raₐ% wl_seq, inl_snd, tMap_zero, Mor.zero_seq, add_zero, slide]
  have fp : f ≫ₐ p = p ≫ₐ x ▷ₐ Y := by
    unfold p f block
    rw [Mor.add_seq, slide, Mor.seq_assoc, Mor.seq_assoc, ← wl_seq, Mor.seq_assoc,
      inl_snd, Mor.seq_zero, tMap_zero, Mor.seq_zero, Mor.seq_zero, add_zero]
  have bf : b ≫ₐ f = x.ker.incl ▷ₐ Y ≫ₐ D ≫ₐ W ◁ₐ (i ≫ₐ inl) := by
    unfold b f block
    rw [Mor.seq_assoc, Mor.seq_add, ← slide, ← raₐ% wl_seq, inr_snd, tMap_aid,
      Mor.aid_seq, Mor.seq_add, ← raₐ% wr_seq, z, zero_tMap, Mor.zero_seq, zero_add]
  have h := rk_three f a b p q
    (by rw [fp]; unfold a p; rw [← raₐ% wl_seq, inl_snd, tMap_zero, Mor.zero_seq])
    (by rw [fp]; unfold b p
        rw [Mor.seq_assoc, ← raₐ% wl_seq, inr_snd, tMap_aid, Mor.aid_seq, ← wr_seq, z, zero_tMap])
    (by rw [raₐ% af]; unfold q
        rw [← slide, ← raₐ% wr_seq, z', zero_tMap, Mor.zero_seq])
  have m : (inl : Mor X (bip X Y)).Monic := by
    apply Mor.Monic.of_seq (g := fst)
    rw [inl_fst]
    exact (IsoA.refl X).hom_monic
  have s : p.Epic := by
    apply (tLeft_exact W).map_epic
    apply Mor.Epic.of_seq (f := inr)
    rw [inr_snd]
    exact (IsoA.refl Y).hom_epic
  let u := x.range.quot ◁ₐ (i ≫ₐ (inl : Mor X (bip X Y)))
  have mu : u.Monic := (tLeft_exact _).map_monic (hi.seq m)
  have ma : a.Monic := (tLeft_exact _).map_monic m
  have bfq : b ≫ₐ f ≫ₐ q = (x.ker.incl ▷ₐ Y ≫ₐ D ≫ₐ x.range.proj ▷ₐ Y) ≫ₐ u := by
    rw [raₐ% bf]
    unfold q
    rw [← slide, Mor.seq_assoc, Mor.seq_assoc]
  rw [af, fp, bfq, Length.rk_seq_monic _ _ mu, Length.rk_seq_monic _ _ ma,
    Length.rk_epic_seq _ s, rk_wr, rk_wr] at h
  rw [Length.bip, add_mul]
  exact h

theorem grow_gain (i : Mor Y X) (hi : i.Monic)
    (e : Mor (B ⊗ₒ X) (B ⊗ₒ Y)) (k : ℕ) :
    len C (bip X Y) * r (run i e ^ (k+1)) + pulse (run i e) k ≤
      r (run i (grow e) ^ (k+1)) := by
  rw [← rk_pre_iso (tSwapRight B Y (bip X Y)) (run i (grow e) ^ (k+1)),
    rotate_pow, rk_post_iso]
  exact block_gain i hi _ _

end

/-!
## Limit

Short substitute for the most technical part of the manuscript's argument:
normalized ranks of each power are bounded monotone, since adding a fresh
position makes an upper triangular extension. Rank gain thus tends to zero.
Detector and replication across input positions (see `pulse_bounds`) then
make the limiting ranks a concave sequence in the power.
-/

section

open Filter Topology

private theorem arch {x b : ℝ} (h : ∀ n : ℕ, n*x ≤ b) : x ≤ 0 := by
  by_contra! h'
  obtain ⟨n, hn⟩ := Archimedean.arch (b+1) h'
  rw [nsmul_eq_mul] at hn
  linarith [h n]

private theorem flat {y : ℝ} (f : ℕ → ℝ)
    (hlo : ∀ k, 0 ≤ f k) (hhi : ∀ k, f k ≤ y) (hz : f 0 = y)
    (hc : ∀ k, f k - 2 * f (k+1) + f (k+2) ≤ 0) :
    f 1 = y := by
  have h (k : ℕ) : y - f 1 ≤ f k - f (k+1) := by
    induction k with
    | zero => exact le_of_eq (by rw [hz])
    | succ k ih => linarith only [ih, hc k]
  have g (k : ℕ) : k * (y - f 1) ≤ y - f k := by
    induction k with
    | zero => simp [hz]
    | succ k ih => rw [Nat.cast_succ]; linarith only [ih, h k]
  exact le_antisymm (hhi 1) (sub_nonpos.mp (arch (b := y)
    (fun k => (g k).trans (sub_le_self _ (hlo k)))))

private theorem normalized {y s : ℝ} (hy : 0 < y) (hs : 0 < s)
    (a p : ℕ → ℕ → ℝ)
    (hz : ∀ n, a 0 n = y)
    (hlo : ∀ k n, 0 ≤ a k n) (hhi : ∀ k n, a k n ≤ y)
    (hp : ∀ k n, 0 ≤ p k n)
    (pulse : ∀ k n, p k n ≤ s * (a (k+1) (n+1) - a (k+1) n))
    (rep : ∀ k n (m : ℕ), y * m * (a k n - 2 * a (k+1) n + a (k+2) n) ≤
        y^2 * (k+1) + (m * ((m:ℝ)-1)/2) * p k n) :
    Tendsto (a 1) atTop (𝓝 y) := by
  let u k := ⨆ n, a k n
  have mono (k : ℕ) : Monotone (a k) := by
    apply monotone_nat_of_le_succ
    intro n
    cases k with
    | zero => rw [hz, hz]
    | succ k =>
      apply sub_nonneg.mp
      exact nonneg_of_mul_nonneg_right ((hp k n).trans (pulse k n)) hs
  have lim (k : ℕ) : Tendsto (a k) atTop (𝓝 (u k)) := by
    refine tendsto_atTop_ciSup (mono k) ⟨y, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hhi k n
  have lim0 : u 0 = y := tendsto_nhds_unique (lim 0)
    (by rw [show a 0 = fun _ => y from funext hz]; exact tendsto_const_nhds)
  have limp (k : ℕ) : Tendsto (p k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (hp k) (pulse k)
    simpa using ((((lim (k+1)).comp (tendsto_add_atTop_nat 1)).sub (lim (k+1))).const_mul s)
  have hc (k : ℕ) : u k - 2 * u (k+1) + u (k+2) ≤ 0 := by
    suffices y * (u k - 2 * u (k+1) + u (k+2)) ≤ 0 by
      exact nonpos_of_mul_nonpos_right this hy
    apply arch (b := y^2 * (k+1))
    intro m
    have t := le_of_tendsto_of_tendsto'
      ((((lim k).sub ((lim (k+1)).const_mul 2)).add (lim (k+2))).const_mul (y * m))
      (tendsto_const_nhds.add ((limp k).const_mul (m * ((m:ℝ)-1)/2)))
      (fun n => rep k n m)
    rw [← mul_assoc, mul_comm (m:ℝ)]
    simpa using t
  rw [← flat u (fun k => ge_of_tendsto' (lim k) (hlo k))
    (fun k => le_of_tendsto' (lim k) (hhi k)) lim0 hc]
  exact lim 1

variable {C : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
variable {X Y : C}
local notation "d" => len C
local notation "r" => Length.rk (len C)

theorem len_acc (X Y : C) (n : ℕ) :
    d (acc X Y n) = (d X + d Y)^n := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc, len_tObj, ih, Length.bip, pow_succ]

variable [QLinear C]

/-- The rank estimate in the generality needed for adjoining a retraction. -/
theorem run_limit (i : Mor Y X) (hi : i.Monic) (hy : 0 < d Y) :
    Tendsto (fun n => r (run i (exchange X Y n)) / d (acc X Y n)) atTop (𝓝 (d Y)) := by
  have hs : 0 < d (bip X Y) := by rw [Length.bip]; exact add_pos_of_nonneg_of_pos ((d).nonneg _) hy
  have hb (n : ℕ) : 0 < d (acc X Y n) := by
    rw [len_acc, ← Length.bip]
    exact pow_pos hs n
  let z n := run i (exchange X Y n)
  have one : Tendsto (fun n => r (z n ^ 1) / d (acc X Y n)) atTop (𝓝 (d Y)) := by
    apply normalized hy hs
      (fun k n => r (z n ^ k) / d (acc X Y n))
      (fun k n => pulse (z n) k / d (acc X Y n))
    · intro n
      rw [pow_zero, Mor.one_def, Length.rk_aid, len_tObj, div_eq_iff (hb n).ne', mul_comm]
    · exact fun k n => div_nonneg ((d).rk_nonneg _) (hb n).le
    · intro k n
      rw [div_le_iff₀ (hb n), mul_comm, ← len_tObj]
      exact (d).rk_le_tgt _
    · exact fun k n => div_nonneg (pulse_nonneg ..) (hb n).le
    · intro k n
      have g : d (bip X Y) * r (z n ^ (k+1)) + pulse (z n) k ≤ r (z (n+1) ^ (k+1)) :=
        grow_gain i hi (exchange X Y n) k
      rw [show d (acc X Y (n+1)) = d (acc X Y n) * d (bip X Y) by rw [acc, len_tObj],
        ← div_div, mul_sub, mul_div_cancel₀ _ hs.ne', ← mul_div_assoc, ← sub_div,
        div_le_div_iff_of_pos_right (hb n), le_sub_iff_add_le']
      exact g
    · intro k n m
      rw [← mul_div_assoc, ← sub_div, ← add_div, ← mul_div_assoc, div_le_iff₀ (hb n),
        add_mul, mul_assoc ((d Y)^2), mul_assoc (_ / 2), div_mul_cancel₀ _ (hb n).ne']
      exact pulse_bounds (z n) k m hy
  simpa only [pow_one] using one

theorem exists_exchange (i : Mor Y X) (hi : i.Monic) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, (d Y - ε) * d (acc X Y n) < r (run i (exchange X Y n)) := by
  by_cases h : 0 < d Y
  · obtain ⟨n, hn⟩ := ((run_limit i hi h).eventually
      (lt_mem_nhds (sub_lt_self (d Y) hε))).exists
    have hb : 0 < d (acc X Y n) := by
      rw [len_acc]
      exact pow_pos (add_pos_of_nonneg_of_pos ((d).nonneg _) h) n
    exact ⟨n, (lt_div_iff₀ hb).mp hn⟩
  · refine ⟨0, lt_of_lt_of_le ?_ ((d).rk_nonneg _)⟩
    rw [len_acc, pow_zero, mul_one]
    exact sub_neg.mpr ((not_lt.mp h).trans_lt hε)

/-- P1, `exist:exchange`. -/
theorem exchange_limit (Y : C) (hy : 0 < d Y) :
    Tendsto (fun n => r (exchange Y Y n) / (2 * d Y)^n) atTop (𝓝 (d Y)) := by
  simpa [run, len_acc, two_mul] using run_limit (aid Y) (IsoA.refl Y).hom_monic hy

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Exchange
