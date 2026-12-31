module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Action
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Columns
import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Restrict

/-!
# Hölder composition via rearrangement

Powers give the inequality for any cut. We reuse optimal-cut here (just the
upper-bound direction needed). Then repeat splitting as in
price:arcs:holder.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Trim
open scoped Ac
open Entropy Entropy.Moment Entropy.Rear
open Filter Topology NNReal
variable {C : Ac.{0}} [Tensor C] (r : Rank C) {X Y Z : C}

lemma binary (f : Mor X Y) (g : Mor Y Z) {u : ℝ} (h : 0 < u) (k : u < 1) :
    r.val (f ≫ₐ g) ≤ (r.trim 0 u).val f ^ u * (r.trim u 1).val g ^ (1 - u) := by
  rw [mul_comm, ← coe_le_coe, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow]
  obtain ⟨_, lub, lim⟩ := optimal r g f
  refine le_trans (ge_of_tendsto lim ?_) (lub.1 ?_)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← rt_pow (n := n) (x := ((r.val (f ≫ₐ g)) : ℝ)) (by positivity) hn, ← cost_pow, compose_pow]
    exact rt_le (by positivity) (rearrange ..)
  · exact ⟨(1 - u)⁻¹, u⁻¹, Real.holderConjugate_iff.mpr
      ⟨(one_lt_inv₀ (by linarith)).mpr (by linarith), by simp⟩,
      by simp [Moment.R, Moment.L]⟩

public lemma split_prefix (f : Mor X Y) (g : Mor Y Z) {a b : ℝ}
    (h : 0 < a) (lt : a < b) (k : b ≤ 1) :
    (r.trim 0 b).val (f ≫ₐ g) ^ b ≤
      (r.trim 0 a).val f ^ a * (r.trim a b).val g ^ (b - a) := by
  have p := h.trans lt
  have v := div_pos h p
  have w := (div_lt_one p).mpr lt
  apply (rpow_le_rpow (binary _ _ _ v w) p.le).trans_eq
  have cut : Cut 0 b := ⟨le_rfl, p, k⟩
  rw [nest _ cut ⟨le_rfl, v, w.le⟩, nest _ cut ⟨v.le, w, le_rfl⟩,
    mul_rpow, ← rpow_mul, ← rpow_mul, sub_mul 1, div_mul_cancel₀ _ p.ne',
    sub_zero, mul_div_cancel₀ _ p.ne']
  simp

lemma holder (n : ℕ) (t : ℕ → ℝ) (ht : t 0 = 0) (ht' : t n = 1)
    (inc : ∀ k < n, t k < t (k + 1))
    (X : ℕ → C) (f : ∀ k, Mor (X k) (X (k + 1))) :
    r.val (compose X f n) ≤ ∏ k ∈ Finset.range n,
      (r.trim (t k) (t (k + 1))).val (f k) ^ (t (k + 1) - t k) := by
  have mono (k j : ℕ) (hk : k ≤ j) (hj : j ≤ n) : t k ≤ t j := by
    induction j, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (inc j (by omega)).le
  have pos (k : ℕ) (p : 0 < k) (q : k ≤ n) : 0 < t k :=
    ht ▸ (inc 0 (by omega)).trans_le (mono 1 k p q)
  let charge k := (r.trim (t k) (t (k + 1))).val (f k) ^ (t (k + 1) - t k)
  have bound (k : ℕ) (hk : k ≤ n) :
      (r.trim 0 (t k)).val (compose X f k) ^ t k ≤ ∏ i ∈ Finset.range k, charge i := by
    induction k with
    | zero => simp [ht]
    | succ k ih =>
      have kk : k < n := by omega
      rw [Finset.prod_range_succ]
      refine le_trans ?_ (mul_le_mul_left (ih kk.le) (charge k))
      unfold charge
      rcases eq_or_ne k 0 with e|e
      · subst k
        simp [ht, compose, Mor.aid_seq]
      · exact split_prefix r _ _ (pos k (by omega) kk.le) (inc k kk) (ht' ▸ mono _ n hk le_rfl)
  specialize bound n le_rfl
  rw [ht', rpow_one, whole] at bound
  exact bound

/-- Trim action, including Hölder composition. See Action. -/
public theorem trimAction (C : Ac.{0}) [Tensor C] : Action C where
  isTrim r _ _ cut := (cut.duet r).isTrim
  le r _ _ cut _ _ f :=
    let d := cut.duet r
    (d.2.le f.op).trans (d.1.le f)
  scalar r _ _ cut := (cut.duet r).scalar
  whole := whole
  action := nest
  natural r s F h _ _ cut := by
    obtain ⟨x, y⟩ := cut.duet r
    obtain ⟨u, v⟩ := cut.duet s
    intro _ _ f
    exact y.natural v (F := F.op) (fun _ _ g => x.natural u h g.unop) f.op
  continuous l r s hr u v i j hu hv he hij _ _ f := by
    obtain ⟨x, y⟩ := hij.duet s
    have p := hu.const_sub 1
    have h : Step.Converges l _ _ := x.continuous (fun g => hr g) p (he.mono fun n hn => (hn.duet (r n)).1)
    exact y.continuous (fun g => h g.unop) ((hv.sub hu).div p x.pos.ne')
      (he.mono fun n hn => (hn.duet (r n)).2) f.op
  mono r s hd h i j cut _ _ f := by
    refine (cut.duet r).isTrim.least (e := (s.trim i j).quoted) ?_ f
    have c := (cut.duet s).isTrim.candidate
    refine ⟨by rw [hd]; exact c.toSoft, ?_⟩
    intro X Y g
    rw [hd]
    exact (h g).trans (c.cover g)
  holder := holder

end Trim

end OAI.NumberTheory.Langlands.BlochKato.Price
