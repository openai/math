module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Routes
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic

/-!
# Simple switch upper bound

Two wires, same row data, destination changed. Upper bound
exponentially small for sufficiently negative second branch score,
using excess at a carefully chosen *finite* hub separation;
fix also a transverse translation.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare
open OAI.NumberTheory.HeckeWeil T Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft View)
open scoped Classical
noncomputable section

@[expose] public def breadth (h J : ℝ) : ℝ := (J + h + √(J^2 + h^2)) / 2

@[expose] public def burst (h L J t : ℝ) : ℝ :=
  breadth h J * exp ((h^2 * L / (2 * J) - t) / breadth h J)

public lemma breadth_bounds {h J : ℝ} (hh : 0 ≤ h) (hJ : 0 ≤ J) :
    J ≤ breadth h J ∧ breadth h J ≤ J + h := by
  have := sq_sqrt (show 0 ≤ J^2 + h^2 by positivity)
  have := sqrt_nonneg (J^2 + h^2)
  unfold breadth; constructor
  · nlinarith
  · nlinarith

variable (f : Fare)
variable {A : Type} [Finite A] [Nonempty A] {g : Gen ℚ A}

private def branch (r : Routes g) (i : Bool) : A × g.X → ℚ :=
  fun p => r.slice i p.1 p.2

variable [Price.ScoreRules] [WidthAPI]

private lemma score_branch (r : Routes g) (i : Bool) {y : Plane} {t : ℝ}
    (hv : r.view i = View.atom y A) (hs : ∀ a, g.s (r.x i a) = t) (J : ℝ) :
    f.price.score (g.place 1 (hub J)) (g.s ∘ Prod.snd) (branch r i) =
      ↑(t + dist (hub J) (cloud 1 y) * log (Nat.card A)) := by
  let := Fintype.ofFinite A
  rw [f.score_diagonal (sep_place ..) (score_place ..)
    (fun a => (a, r.x i a)) (hub J) (cloud 1 y)]
  · simp [hs, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card]
  · intro v a b
    change ((v = hub J → a = b) ∧ ((r.view i).map (cloud 1)).rel v a b) ↔ _
    rw [hv, View.map_atom, or_imp]
    rfl
  · rintro ⟨a,k⟩ h
    simp [branch, Routes.slice] at h
    subst k; exact ⟨a,rfl⟩
  · simp [branch, Routes.slice]

variable [Law.VolRules]

omit [WidthAPI] in
private lemma two_branch (r : Routes g) {u : Finset Site} (hu : u.Nonempty)
    (hw : 0 < width u) (J : ℝ) (supp : (g.place 1 (hub J)).supp ⊆ u)
    (t : Bool → ℝ) (ht : ∀ i,
      f.price.score (g.place 1 (hub J)) (g.s ∘ Prod.snd) (branch r i) =
        ↑(t i) + ↑(J * log (Nat.card A))) :
    f.law.vol 1 g ≤ width u * log (∑ i, exp (t i / width u)) := by
  have he : g.tensor = ∑ i, branch r i := by
    ext; rw [Finset.sum_apply]; exact r.slices ..
  refine (Law.vol_le_hub _ _ r.full J).trans ?_
  rw [Tariff.cold_c, add_zero, sub_le_iff_le_add, ← WithBot.coe_le_coe, f.price_real r.full,
    Price.hubPrice, he]
  refine (Price.score_sum_le _ (sep_place ..) (score_place ..) hu supp _).trans ?_
  rw [Tariff.cold_c, add_zero, mul_zero, zero_mul, WithBot.coe_zero, add_zero]
  simp_rw [ht]
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const, soft_real hw, ← WithBot.coe_add]

private lemma aligned (r : Routes g) {y : Plane} (hg : g.In {y}) {t : ℝ}
    (hl : r.view false = View.atom 0 A) (hr : r.view true = View.atom y A)
    (hs : ∀ i a, g.s (r.x i a) = if i then -t else 0)
    {J : ℝ} (hJ : 0 < J) :
    f.law.vol 1 g ≤ burst ‖y‖ (log (Nat.card A)) J t := by
  let L := log (Nat.card A)
  let d := √(J^2 + ‖y‖^2)
  let u := ({hub J, cloud 1 0, cloud 1 y} : Finset Site)
  have h1 : dist (hub J) (cloud 1 0) = J := by simp [hub, cloud, abs_of_pos hJ]
  have h2 : dist (hub J) (cloud 1 y) = d := by
    rw [WithLp.prod_dist_eq_of_L2]
    simp [hub, cloud, d]
  have he : width u = breadth ‖y‖ J := by
    rw [width_triangle, h1, cloud_dist, dist_zero_left, dist_comm, h2]
    rfl
  have hw : 0 < breadth ‖y‖ J := hJ.trans_le (breadth_bounds (norm_nonneg y) hJ.le).1
  refine (f.two_branch r (by simp [u]) (he.symm ▸ hw) J ?_
    (fun i => if i then (d-J)*L-t else 0) ?_).trans ?_
  · rintro p ⟨⟨a,x⟩,⟨b,z⟩,h⟩
    by_contra hn
    apply h
    refine ⟨by rintro rfl; exact (hn (by simp [u])).elim, ?_⟩
    rintro q rfl
    by_contra hq
    have hq' : q = 0 ∨ q = y := by simpa using hg ⟨x,z,hq⟩
    apply hn
    rcases hq' with rfl|rfl <;> simp [u]
  · rintro (_|_)
    · rw [f.score_branch r _ hl (hs _), h1]; simp
    · rw [f.score_branch r _ hr (hs _), h2, ← WithBot.coe_add]
      congr 1
      simp [L]; ring
  · simp only [Fintype.sum_bool, he, burst, reduceIte, Bool.false_eq_true,
      zero_div, exp_zero, mul_le_mul_iff_right₀ hw]
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_sub_cancel_right, exp_le_exp, div_le_div_iff_of_pos_right hw,
      sub_le_sub_iff_right t, le_div_iff₀ (by positivity)]
    have hd : d^2 = J^2 + ‖y‖^2 := sq_sqrt (by positivity)
    have hL : 0 ≤ L := log_nonneg (by exact_mod_cast Nat.card_pos)
    change _ ≤ ‖y‖^2 * L
    linear_combination L*hd + L * (sq_nonneg (d-J))

/-- Two wires to distinct sites, one shifted by -t. Either orientation. -/
public lemma switch_upper [StripAPI] (r : Routes g) (hg : g.In {f.z})
    (hv : ((r.view false = View.atom 0 A) ∧ (r.view true = View.atom f.z A)) ∨
      ((r.view false = View.atom f.z A) ∧ (r.view true = View.atom 0 A)))
    {t : ℝ} (hs : ∀ i a, g.s (r.x i a) = if i then -t else 0)
    {J : ℝ} (hJ : 0 < J) :
    f.law.vol 1 g ≤ burst f.h (log (Nat.card A)) J t := by
  rcases hv with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact f.aligned r hg hl hr hs hJ
  rw [← Law.vol_transl _ (Law.good_of_nonarch _ not_false) _ r.full (-f.z),
    h, ← norm_neg]
  refine f.aligned (r.move _) ?_ ?_ ?_ hs hJ
  · intro p hp
    change p ∈ (g.view.map _).supp at hp
    rw [View.supp_map] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    have : q = 0 ∨ q = f.z := by simpa using hg hq
    rcases this with rfl|rfl <;> simp
  · rw [Routes.view_move, hl, View.map_atom, add_neg_cancel]
  · rw [Routes.view_move, hr, View.map_atom, zero_add]

end
end OAI.NumberTheory.BSD.RADCOM.Sep.Fare
