module

public import OAI.NumberTheory.ABC.Effective.Line.Saturation
import OAI.NumberTheory.ABC.Witt.WeightsBasic

/-!
# The upper-level induction step

Assuming the log norm estimates for lower polynomials at suitable scale,
show saturation has small cost even in the ordinary log norm, by induction
on the number of words. Since iterating `δ` advances to level `k`, this
controls every level-`k` tangent derivative.

A final application to terminal words achieves both log norm estimates at level `k`.
-/

public section
namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

variable {σ K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {M : ℕ} {g : Data σ s M p K Γ} {j k : Fin s} {i : σ}
variable {a f h : WP σ s K}

attribute [local instance] Data.faithful
local notation "v" => g.μ s
local notation "v⁺" => g.μ j.val
local notation "δ" => D p i j

variable {c : WithBot Γ} {d : ℝ}

variable (g j k) in
/-- Estimates needed on lower elements, up to degree `d`, with error `c` at
least the cost of differentiation `δ`. -/
structure Stable (d : ℝ) (c : WithBot Γ) : Prop where
  cheap : (M * p ^ j.val) • g.t ≤ c
  lower {a : WP σ s K} (ha : Lower p k a) (hd : Deg (wt p) d a) (hne : a ≠ 0) :
    max 0 (v⁺ a) ≤ v a + c

theorem Stable.mono (st : Stable g j k d c) {d' : ℝ} (hle : d' ≤ d) :
    Stable g j k d' c :=
  ⟨st.cheap, fun ha hd => st.lower ha (hd.mono hle)⟩

theorem Stable.nonneg (st : Stable g j k d c) : 0 ≤ c :=
  le_trans (nsmul_nonneg g.nonneg _) st.cheap

variable {T : Finset (List σ)} {w : List σ}

open scoped Classical in
variable (i j) in
theorem Supported.erase (hs : Supported p k T f) (ha : Lower p k a)
    (hw : word p k w f = a) :
    Supported p k (T.erase w) (a * δ f - δ a * f) := by
  intro l hl
  rw [map_sub, ha.word_mul, word_tangent, (ha.tangent i j).word_mul]
  by_cases he : l = w
  · rw [he, hw, mul_comm, sub_self]
  · rw [hs l (fun hl' => hl (Finset.mem_erase.mpr ⟨he, hl'⟩))]
    simp

/-- Paying at most `c` per word, the ordinary norm is preserved by saturation. -/
theorem Sat.bound (hh : Sat g j k i f h) (hs : Supported p k T f)
    (hd0 : 0 ≤ d) (hf : Deg (wt p) d f) (st : Stable g j k (2 ^ T.card * d) c) :
    v h ≤ v f + T.card • c := by
  classical
  induction T using Finset.strongInductionOn generalizing d f h with
  | _ T ih =>
    by_cases hz : f = 0
    · rw [hh.eq_zero hz, (v).map_zero]
      exact bot_le
    obtain ⟨w, hw, hne, ha⟩ := hs.top hz
    let a := word p k w f
    let b := word p k w h
    let z := a * δ f - δ a * f
    have hda : Deg (wt p) d a := deg_word' hf w
    have hdz : Deg (wt p) (d + d) z :=
      (hda.mul (deg_tangent' hf i j)).sub ((deg_tangent' hda i j).mul hf)
    have he : v (a * h - b * f) ≤ v z + (T.erase w).card • c := by
      apply ih _ (Finset.erase_ssubset hw) (hh.eliminate ha hne) (hs.erase j i ha rfl)
        (add_nonneg hd0 hd0) hdz
      rwa [← two_mul, ← mul_assoc, ← pow_succ, Finset.card_erase_add_one hw]
    have hpow : d ≤ 2 ^ T.card * d := le_mul_of_one_le_left hd0 (one_le_pow₀ (by norm_num))
    have hba : v b ≤ v a + c := calc
      _ ≤ v⁺ b := g.enlarge j b
      _ ≤ v⁺ a := (hh.on_word w).plus
      _ ≤ _ := (le_max_right ..).trans ((st.mono hpow).lower ha hda hne)
    have cheap (x) : v (δ x) ≤ v x + c :=
      (g.tangent i j x).trans (add_le_add le_rfl st.cheap)
    have hvz : v z ≤ v a + (v f + c) := by
      apply (v).map_sub_le
      · rw [(v).map_mul]
        exact add_le_add le_rfl (cheap f)
      · rw [(v).map_mul, add_comm (v f), ← add_assoc]
        exact add_le_add (cheap a) le_rfl
    change a ≠ 0 at hne
    apply WithBot.le_of_add_le_add_left ((v).ne_bot hne)
    rw [← (v).map_mul, ← Finset.card_erase_add_one hw, succ_nsmul',
      ← sub_add_cancel (a * h) (b * f)]
    apply (v).map_add_le
    · rw [← add_assoc (v f), ← add_assoc]
      exact he.trans (add_le_add hvz le_rfl)
    · rw [(v).map_mul, add_comm (v f), ← add_assoc]
      exact add_le_add (hba.trans (add_le_add le_rfl
        (le_add_of_nonneg_right (nsmul_nonneg st.nonneg _)))) le_rfl

variable {L : ℕ} [Finite σ] [CharP K p]
local notation "N" => Finset.card (words σ L)
local notation "S" => (p : ℝ) ^ k.val

/-- Each application of a level-`k` tangent now costs at most `N • c`.
Here is where iterating `p` times to advance one slot is crucial. -/
theorem Stable.word_bound (hj : k.val = j.val + 1) (hd : Deg (wt p) (L * S) f)
    (st : Stable g j k (2 ^ N * (L * S)) c) (l : List σ) :
    v (word p k l f) ≤ v f + (l.length * N) • c := by
  induction l with
  | nil => simp [word_nil]
  | cons i l ih =>
    have hx := deg_word' (k := k) hd l
    rw [word_cons, ← iterate_D p i j k hj, List.length_cons, add_mul,
      one_mul, add_smul, ← add_assoc]
    exact ((Sat.iterate p).bound (supported hx) (by positivity) hx st).trans
      (add_le_add ih le_rfl)

/-- Upper-level step.

* Lower bound: choose a last nonzero tangent derivative. By the lower
  polynomial estimate, its log norm isn't much below zero.
* Comparison: choose a last tangent derivative that preserves the
  enlarged log norm (at level `k`, not `j`). By `Data.recover`, that
  derivative no longer benefits from the enlargement.

In both cases apply the cost bound in the ordinary log norm for the
chosen derivative. -/
theorem Stable.advance (hj : k.val = j.val + 1) (hL : L < p)
    (st : Stable g j k (2 ^ N * (L * S)) c)
    (hf : f ≠ 0) (hd : Deg (wt p) (L * S) f) :
    max 0 (g.μ k.val f) ≤ v f + (L * N + 1) • c := by
  rw [succ_nsmul, ← add_assoc]
  have cost {l : List σ} (hl : l ∈ words σ L) :
      v (word p k l f) ≤ v f + (L * N) • c :=
    (st.word_bound hj hd l).trans (add_le_add le_rfl
      (nsmul_le_nsmul_left st.nonneg (Nat.mul_le_mul_right _ (mem_words.mp hl))))
  refine max_le ?_ ?_
  · obtain ⟨l, hl, hne, hlo⟩ := (supported hd).top hf
    have st' := st.mono (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    exact le_trans ((le_max_left ..).trans (st'.lower hlo (deg_word' hd l) hne))
      (add_le_add (cost hl) le_rfl)
  · obtain ⟨l, hl, hpres, hlast⟩ := (supported hd).terminal
      (fun x => g.μ k.val f ≤ g.μ k.val x) (by simpa using hf) le_rfl
    apply hpres.trans
    refine le_trans ?_ ((cost hl).trans (le_add_of_nonneg_right st.nonneg))
    by_contra! h
    obtain ⟨i, hi⟩ := g.recover k hL (deg_word' hd l) h
    exact hlast i (hpres.trans hi)

end OAI.NumberTheory.ABC.Effective.Line.Valued
