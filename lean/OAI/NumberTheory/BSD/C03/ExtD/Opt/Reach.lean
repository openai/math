module

public import OAI.NumberTheory.BSD.C03.ExtD.Opt.Mean
public import OAI.NumberTheory.BSD.Prob.Degree.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Reach of the quadratic score family

This file gives criteria for membership in the closure of a set of
generators in a single lattice of cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C03.ExtD

open HeckeWeil.AR

variable {L : Type*} [RankLat L]

/-! ## Targeting binary meet and join -/

private def Target (u v a : L) (t : ℝ) : Prop :=
  ∀ x : L, dist a x ≤
    2*(gap x u + gap x v - (gap a u + gap a v)) + t * (len x - len a)

private lemma meet_target (u v : L) : Target u v (u ⊓ v) (-1) := by
  intro x
  rw [dist_eq_d1, d1_eq, gap_of_le (inf_le_left (b := v)),
    gap_of_le (inf_le_right (a := u))]
  have h := gap_inf_le x x u v
  rw [inf_idem] at h
  linear_combination 2 * h - gap_sub_rev x (u ⊓ v)

private lemma join_target (u v : L) : Target u v (u ⊔ v) (-3) := by
  intro x
  rw [dist_eq_d1, d1_eq, gap_of_ge (le_sup_left (b := v)),
    gap_of_ge (le_sup_right (a := u))]
  have h := gap_sup_le u v x x
  rw [sup_idem] at h
  linear_combination
    2*h + gap_sub_rev x (u ⊔ v) - 2 * gap_sub_rev x u - 2 * gap_sub_rev x v

lemma retain_pair (D : Degree L) (G : Set L) {u v : L}
    (hu : D.reg u) (hv : D.reg v)
    (hm : ∀ (b : Bid) (r : ℝ), 0 ≤ r → ∃ x ∈ G, ∀ a : L, D.reg a →
      b.prize (D.d a - (r * gap a u + r * gap a v)) (len a) ≤
      b.prize (D.d x - (r * gap x u + r * gap x v)) (len x)) :
    u ⊓ v ∈ closure G ∧ u ⊔ v ∈ closure G := by
  suffices ∀ {a : L} {t : ℝ}, D.reg a → Target u v a t → a ∈ closure G from
    ⟨this (D.reg_inf hu hv) (meet_target u v), this (D.reg_sup hu hv) (join_target u v)⟩
  intro a t ha ht
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨C, hC⟩ := D.bdd_all
  obtain ⟨m, hm'⟩ := exists_gt (max 0 ((C + (total L)^2 - D.d a) / ε))
  obtain ⟨hp, hbig⟩ := max_lt_iff.mp hm'
  let b : Bid := ⟨m * t, 1, one_pos⟩
  obtain ⟨x, hx, h⟩ := hm b (2*m) (mul_nonneg (by norm_num) hp.le)
  refine ⟨x, hx, lt_of_mul_lt_mul_left ?_ hp.le⟩
  refine lt_of_le_of_lt ?_ ((div_lt_iff₀ hε).mp hbig)
  have this := (b.prize_lo _ _).trans <| (h a ha).trans <|
    b.prize_hi _ (len_nonneg x) (len_le_total x)
  dsimp only [b] at this
  linear_combination this + hC x + m * ht x

/-! ## Generators as prefixes -/

/-- A score maximizer must be the (weak) prefix at its linearized strike. -/
lemma weak_of_prize (D : Degree L) (b : Bid) {x : L} (hx : D.reg x)
    (hw : ∀ t, D.Opt t (D.weak t))
    (h : ∀ y, D.reg y → b.prize (D.d y) (len y) ≤ b.prize (D.d x) (len x)) :
    D.weak (b.strike (len x)) = x := by
  let t := b.strike (len x)
  let y := D.weak t
  have ho : D.d y - t * len y = D.call t := (hw t).eq
  have hi : D.call t + b.β * (len y - len x)^2 ≤ D.d x - t * len x := by
    rw [← ho]
    exact b.tangent (h y (hw t).reg)
  have hl : len y = len x := by
    by_contra hn
    exact (lt_add_of_pos_right (D.call t) (mul_pos b.pos
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))).not_ge (hi.trans (D.le_call hx t))
  apply Eq.symm
  refine eq_of_len ?_ hl.le
  have xo : D.Opt t x := D.opt_iff.mpr ⟨hx, le_antisymm (D.le_call hx t) (by simpa [hl] using hi)⟩
  exact le_sSup (s := {z | D.Opt t z}) xo

/-! ## Passing to the limit in scores -/

open Filter Topology

lemma lim_prize (b : Bid) {ι : Type*} {l : Filter ι} {k r d : ι → ℝ}
    {K R D V : ℝ} {ok : Prop}
    (hd : ∀ a, (∀ᶠ i in l, a ≤ d i) → ok ∧ a ≤ D)
    (hk : Tendsto k l (𝓝 K)) (hr : Tendsto r l (𝓝 R))
    (h : ∀ a < V, ∀ᶠ i in l, a ≤ b.prize (d i - k i) (r i)) :
    ok ∧ V ≤ b.prize (D - K) R := by
  let z := V - b.β * R^2 + b.t * R + K
  have near (a : ℝ) (ha : a < z) : ok ∧ a ≤ D := by
    have lt : b.prize (a - K) R < V := by
      unfold Bid.prize
      exact lt_sub_iff_add_lt.mp <| sub_lt_iff_lt_add.mpr <| sub_lt_iff_lt_add.mpr ha
    obtain ⟨c, hlt, hc⟩ := exists_between lt
    have hlim : Tendsto (fun i => b.prize (a - k i) (r i)) l (𝓝 (b.prize (a - K) R)) :=
      ((tendsto_const_nhds.sub hk).sub (hr.const_mul _)).add ((hr.pow 2).const_mul _)
    exact hd a (((hlim.eventually (gt_mem_nhds hlt)).and (h c hc)).mono fun i hi =>
      le_of_not_gt fun hn => hi.1.not_ge (hi.2.trans (b.prize_mono (sub_le_sub hn.le le_rfl) _)))
  obtain ⟨a, ha⟩ := exists_lt z
  refine ⟨(near a ha).1, ?_⟩
  apply sub_le_iff_le_add.mp
  apply le_sub_iff_add_le.mpr
  apply le_sub_iff_add_le.mpr
  exact le_of_forall_lt_imp_le_of_dense fun _ h => (near _ h).2

end OAI.NumberTheory.BSD.C03.ExtD
