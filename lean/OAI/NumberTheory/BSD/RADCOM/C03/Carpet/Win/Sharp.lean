module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Tint

/-!
# Sharp linear transforms

Winner stability implies uniform control over a compact range of
strikes. Suppose another ballot has tolerance small, all scores
at least as good, and that from one symbol's cuts in the winner
we have an isometry into those in the other ballot, matching
votes. Then for a fixed tint, its transform cannot improve by
more than a given epsilon.

No degree compatibility, regularity or lattice compatibility of
this isometry is needed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} {P : Carpet S} {σ : Setup P} {A : S.Obj}

lemma dyed_score (Q : Carpet S) (t : Tint (Q.Cut A)) (p : ℝ) (x) :
    (Q.dyed t).score p x = Q.deg x + t.val x - p * len x := rfl

namespace Ballot

lemma objective_eq (W : Ballot σ) (r : Request P A) (x) :
    W.objective r x =
      (W.Q.dyed (W.tint r)).score r.strike x + r.beta * len x ^ 2 := rfl

lemma objective_lower (W : Ballot σ) (r : Request P A) (x) :
    (W.Q.dyed (W.tint r)).score r.strike x ≤ W.objective r x :=
  le_add_of_nonneg_right (mul_nonneg r.pos.le (sq_nonneg _))

lemma score_upper (W : Ballot σ) (r : Request P A) :
    W.score r.ticket ≤
      (W.Q.dyed (W.tint r)).H r.strike + r.beta * W.Q.rk A ^ 2 :=
  add_le_add ((W.Q.full_dyed _).score_le_H _ (W.reg_vote r))
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (len_nonneg _) (W.Q.len_le_rk _) _) r.pos.le)

namespace Winner

variable {W : Ballot σ} (hw : W.Winner)
include hw

/-- One request tests the transform up to arbitrarily small error,
including on all matching ballots. -/
lemma tester (t : Tint (W.Q.Cut A)) (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Request P A,
      W.score r.ticket ≤ (W.Q.dyed t).H p + ε ∧
      ∀ (V : Ballot σ) (f : W.Q.Cut A → V.Q.Cut A), Isometry f →
        (∀ j, f (W.vote j) = V.vote j) →
        ∀ x, (V.Q.dyed (t.map f)).score p x ≤ V.objective r x + ε := by
  obtain ⟨β, hβ, hb⟩ := exists_pos_mul_lt (half_pos hε) (W.Q.rk A ^ 2)
  obtain ⟨δ, hδ, hd⟩ := exists_pos_mul_lt (half_pos hε) (2 * t.w)
  obtain ⟨u, hu⟩ := (hw.dense A).exists_dist_lt t.u hδ
  obtain ⟨v, hv⟩ := (hw.dense A).exists_dist_lt t.v hδ
  let r : Request P A := .mk (.gen u) (.gen v) t.w t.nonneg p β hβ
  have close : t.w * (dist t.u (W.vote u) + dist t.v (W.vote v)) ≤ ε/2 :=
    (mul_le_mul_of_nonneg_left (add_le_add hu.le hv.le) t.nonneg).trans (by linarith only [hd])
  refine ⟨r, ?_, fun V f hf matchVote x => ?_⟩
  · have le : (W.Q.dyed (W.tint r)).H p ≤ (W.Q.dyed t).H p + ε/2 := by
      refine (W.Q.full_dyed _).H_le_iff.mpr fun x hx => ?_
      have k := (abs_le.mp ((t.ref_dist (s := W.tint r) rfl x).trans close)).1
      have h := (W.Q.full_dyed t).score_le_H p hx
      rw [dyed_score] at h ⊢
      linarith only [k, h]
    exact (W.score_upper r).trans ((add_le_add le
      ((mul_comm β _).le.trans hb.le)).trans (by rw [add_assoc, add_halves]))
  · have val : |(t.map f).val x - (V.tint r).val x| ≤ ε/2 := by
      refine ((t.map f).ref_dist (s := V.tint r) rfl x).trans ?_
      change t.w * (dist (f t.u) (V.vote u) + dist (f t.v) (V.vote v)) ≤ _
      rw [← matchVote u, ← matchVote v, hf.dist_eq, hf.dist_eq]
      exact close
    calc
      _ ≤ (V.Q.dyed (V.tint r)).score p x + ε := by
        rw [dyed_score, dyed_score]
        linarith only [(abs_le.mp val).2, hε]
      _ ≤ _ := add_le_add (V.objective_lower r x) le_rfl

lemma sharp_H (t : Tint (W.Q.Cut A)) (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ V : Ballot σ, V.tol ≤ δ → (∀ j, W.score j ≤ V.score j) →
      ∀ f : W.Q.Cut A → V.Q.Cut A, Isometry f → (∀ i, f (W.vote i) = V.vote i) →
      (V.Q.dyed (t.map f)).H p ≤ (W.Q.dyed t).H p + ε := by
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨r, upper, lower⟩ := hw.tester t p h3
  obtain ⟨δ, hδ, h⟩ := hw.toSharp.objective_le r _ h3
  refine ⟨δ, hδ, fun V tol scores f hf he =>
    (V.Q.full_dyed _).H_le_iff.mpr fun x hx => ?_⟩
  linarith only [upper, lower V f hf he x, h V tol (fun j _ => scores j) x hx]

lemma exact_H (V : Ballot σ) (hz : V.tol = 0) (scores : ∀ j, W.score j ≤ V.score j)
    (f : W.Q.Cut A → V.Q.Cut A) (hf : Isometry f)
    (he : ∀ i, f (W.vote i) = V.vote i) (t : Tint (W.Q.Cut A)) (p : ℝ) :
    (V.Q.dyed (t.map f)).H p ≤ (W.Q.dyed t).H p :=
  le_of_forall_pos_le_add fun _ hε =>
    let ⟨_, hδ, h⟩ := hw.sharp_H t p hε
    h V (hz.le.trans hδ.le) scores f hf he

open Filter Topology in
lemma sharp_uniform (t : Tint (W.Q.Cut A)) {K : Set ℝ} (hc : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ V : Ballot σ, V.tol ≤ δ → (∀ j, W.score j ≤ V.score j) →
      ∀ f : W.Q.Cut A → V.Q.Cut A, Isometry f → (∀ i, f (W.vote i) = V.vote i) →
      ∀ p ∈ K, (V.Q.dyed (t.map f)).H p ≤ (W.Q.dyed t).H p + ε := by
  have h3 : 0 < ε/3 := by positivity
  choose r pos bound using fun q => hw.sharp_H t q h3
  obtain ⟨d, hd, hd'⟩ := exists_pos_mul_lt h3 ((P.rk A).toNNReal : ℝ)
  obtain ⟨s, _, fin, cover⟩ := hc.finite_cover_balls hd
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ s, δ ≤ r q :=
    (eventually_all_finite fin).mpr fun q _ =>
      (eventually_le_nhds (pos q)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, le⟩ := (eventually_mem_nhdsWithin.and small).exists
  refine ⟨δ, hδ, fun V tol scores f hf he p hp => ?_⟩
  obtain ⟨q, hq, pq⟩ := Set.mem_iUnion₂.mp (cover hp)
  have close (B : Ballot σ) (u : Tint (B.Q.Cut A)) :
      |(B.Q.dyed u).H p - (B.Q.dyed u).H q| ≤ ε/3 := by
    rw [← Real.dist_eq]
    refine ((B.Q.full_dyed u).lipschitz_H.dist_le_mul p q).trans ?_
    rw [← rk, B.rk]
    exact (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp pq).le (by positivity)).trans hd'.le
  linarith only [bound q V (tol.trans (le q hq)) scores f hf he,
    (abs_le.mp (close W t)).1, (abs_le.mp (close V (t.map f))).2]

end Winner
end Ballot

/-- Tilted transform approximately attained at any prescribed
regular cut, by a large penalty on distance from the cut. -/
lemma expose_point (Q : Carpet S) {x : Q.Cut A} (hx : Q.Reg x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : Tint (Q.Cut A)) (p : ℝ),
      (Q.dyed t).H p ≤ (Q.dyed t).score p x + ε := by
  have closed : IsClosed {y : Q.Cut A | Q.Reg y ∧ Q.deg x + ε ≤ Q.deg y} :=
    (Q.full A).closed.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.mp closed.isOpen_compl x
    (fun bad => (lt_add_of_pos_right _ hε).not_ge bad.2)
  obtain ⟨c, hc⟩ := (Q.full A).bdd
  let m := (c - Q.deg x) / δ
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr (hc hx)) hδ.le
  have dm : m * δ = c - Q.deg x := div_mul_cancel₀ _ hδ.ne'
  let t : Tint (Q.Cut A) := ⟨x, x, m, hm⟩
  refine ⟨t, m, (Q.full_dyed t).H_le_iff.mpr fun y hy => ?_⟩
  have score (z : Q.Cut A) :
      (Q.dyed t).score m z = Q.deg z + m * len x - m * dist z x := by
    rw [Q.dyed_score, dist_eq_d1, d1, gap, gap, inf_comm x]
    dsimp only [Tint.val, t]
    ring
  rw [score, score, dist_self, mul_zero, sub_zero]
  rcases lt_or_ge (dist y x) δ with hd|hd
  · have hk : Q.deg y < Q.deg x + ε :=
      lt_of_not_ge fun bad => @h y hd ⟨hy, bad⟩
    linarith only [hk, mul_nonneg hm (dist_nonneg (x := y) (y := x))]
  · linarith only [hc hy, dm, mul_le_mul_of_nonneg_left hd hm, hε]

end OAI.NumberTheory.BSD.RADCOM.Carpet
