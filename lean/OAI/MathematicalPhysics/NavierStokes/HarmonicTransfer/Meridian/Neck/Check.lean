module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Neck.Uniform


open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Meridian.Neck
open Analysis.AsymptoticField Set
open scoped FastNormed FastCol FastAv

section
variable [Scale]

section sign
variable {x y : 𝓡}

lemma shift_pos (h : 0 ≤ y) (e : x - y ≺ₐ y) : 0 < x := by
  have d : -(x - y) < y := by ctrop [h, e]
  rwa [neg_sub, sub_lt_self_iff] at d

lemma shift_neg (h : y ≤ 0) (e : x - y ≺ₐ y) : x < 0 := by
  have d : x - y < -y := by ctrop [neg_nonneg.mpr h, e]
  exact (sub_lt_iff_lt_add.mp d).trans_eq (neg_add_cancel _)

lemma neg_strict (h : y < 0) (e : x ≺ₐ y) : y < -x := by
  rw [← neg_lt_neg_iff, neg_neg]
  ctrop [e, neg_pos.mpr h]

end sign

/-! ## Preliminary estimates for a probe

When `ρ ≲ j`, the stream value has predictable sign and size. This gives the
ring tests, and on the barrier (`z = 1`) it forces points of tiny energy
to be near the axis, hence moving upward.
-/

/-- Static sample at an infinitesimal short-loop radius; within tolerance. -/
structure Probe (r : 𝓡) (x : Plane) (s : Sample) : Prop where
  small : Little r
  safe : Safe x
  close : Close r x s

namespace Probe

variable {r x s} (p : Probe r x s)
include p

lemma nn : 0 ≤ x.1 := p.safe.1.1
lemma a : x.1 ≼ₐ 1 := limited_real.mp p.safe.lim.fst
lemma z : x.2 ≼ₐ 1 := limited_real.mp p.safe.lim.snd
lemma dlim : d x ≼ₐ 1 := limited_real.mp (av_d p.safe.lim).limited
lemma e_lim : e x ≼ₐ 1 := limited_real.mp (av_e p.safe.lim).limited
lemma rho : ρ x ≼ₐ 1 := limited_real.mp (limited_ρ p.safe.lim)

lemma err : s.k - P x ≺ₐ (ρ x) ^ 9 := by
  ctrop [p.small.inf, p.close.1, tol9 p.safe, p.safe.rho_pos]

lemma err_a : s.a - Pa x ≺ₐ (ρ x) ^ 8 := by
  ctrop [p.small.inf, p.close.2.1, tol8 p.safe, p.safe.rho_pos]

lemma err_h : s.h - Pz x ≺ₐ (ρ x) ^ 8 := by
  ctrop [p.small.inf, p.close.2.2, tol8 p.safe, p.safe.rho_pos]

omit p in
lemma p_size (h : ρ x ≼ₐ j x) : (ρ x) ^ 9 ≼ₐ P x := by
  rw [P_eq]; ctrop [h, normer_ok.2.1]

lemma k_size (h : ρ x ≼ₐ j x) : (ρ x) ^ 9 ≼ₐ s.k := by
  ctrop [p_size h, p.err]

lemma k_pos (h : ρ x ≼ₐ j x) (hp : 0 < j x) : 0 < s.k := by
  have t : 0 ≤ P x := by rw [P_eq]; have := normer_ok.1; positivity
  exact shift_pos t (by ctrop [p.err, p_size h])

lemma k_neg (h : ρ x ≼ₐ j x) (hp : j x < 0) : s.k < 0 := by
  have t : P x ≤ 0 := by
    rw [P_eq]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg normer_ok.1 hp).le (by positivity)
  exact shift_neg t (by ctrop [p.err, p_size h])

lemma ring4 (d4 : d x = 4) : s.k < -r := by
  have hj : j x = -15 := by rw [j, d4]; norm_num
  have h : ρ x ≼ₐ j x := by ctrop [hj, p.rho]
  exact neg_strict (p.k_neg h (by rw [hj]; norm_num)) (by
    ctrop [hj, (parts_ρ x).1, p.small.inf, p.k_size h])

lemma ring16 (d16 : d x = 16) : r < s.k := by
  have hj : j x = 105 := by rw [j, d16]; norm_num
  have h : ρ x ≼ₐ j x := by ctrop [hj, p.rho]
  ctrop [hj, (parts_ρ x).1, p.small.inf, p.k_size h, p.k_pos h (by rw [hj]; norm_num)]

lemma barrier (hz : x.2 = 1) (he : s.H x ≺ₚ 1) : 0 < s.g x := by
  have h : ρ x ≼ₐ j x := by
    ctrop [(parts_ρ x).2.2, show b x = 0 by simp [b, hz]]
  have hk := p.k_size h
  have ha : x.1 ≺ₐ 1 := by
    unfold Sample.H at he
    ctrop (mode := polylog) [hk, p.safe.rho, he]
  have hd : d x ≺ₐ 1 := by simpa [d, hz] using ha
  have hj : 0 < j x :=
    mul_pos_of_neg_of_neg (sub_neg.mpr (by ctrop [hd])) (sub_neg.mpr (by ctrop [hd]))
  apply shift_pos (p.k_pos h hj).le
  rw [Sample.g, add_sub_cancel_left]
  have hj' : 1 ≼ₐ j x := by unfold j; ctrop [hd]
  ctrop [hk, ha, hj', (parts_ρ x).1, p.close.a p.small.lim p.safe]

/-! ## The normal `U` doesn't get too small on the low-energy region

At infinitesimal `j`, either near `z=1` and `P_a` of order `ρ^8`, or `P_z`
of order `ρ^8`.
-/

lemma high_a (hj : j x ≺ₐ 1) (hd : 1 ≼ₐ 2 * d x - 10)
    (hz : x.2 - 1 ≺ₐ 1) : (ρ x) ^ 8 ≼ₐ s.g x := by
  have ha : 1 ≼ₐ x.1 := by unfold j d at hj; ctrop [hj, hz]
  have h : (ρ x) ^ 8 ≼ₐ Pa x := by
    rw [Pa_eq]
    ctrop [hz, tail_ok x, (lead_ok x).1, hd]
  have k : s.k ≺ₐ (ρ x) ^ 8 := by
    ctrop [p.err, P_eq x, p.rho, hj, limited_real.mp normer_ok.2.2]
  unfold Sample.g
  ctrop [h, ha, k, p.err_a]

lemma high_z (hj : j x ≺ₐ 1) (hd : 1 ≼ₐ 2 * d x - 10)
    (hz : 1 ≼ₐ x.2 - 1) : (ρ x) ^ 8 ≼ₐ s.h := by
  have w : (dirDerivWithin univ (0, 1) b x) ^ 2 ≼ₐ ρ x := by
    have hb := (parts_ρ x).2.1
    unfold b at hb
    rw [dBz]
    have hv : Limited ((0, 1) : Plane) := limited_zero.prod limited_one
    ctrop [hb, hz, p.nn, p.rho, p.z, limited_real.mp (av_e.cd hv p.safe.lim).limited]
  have ht : tail x * dirDerivWithin univ (0, 1) b x ≺ₐ (ρ x) ^ 8 := by
    ctrop [p.safe.rho_pos, w, tail_hit x, (parts_ρ x).1, hj]
  have hl : (ρ x) ^ 8 ≼ₐ Pz x := by
    rw [Pz_eq]
    ctrop [ht, (lead_ok x).1, hd, hz]
  ctrop [hl, p.err_h]

lemma regular (he : |s.H x| ≤ r) : 1 ≼ₚ cmag (s.U x) := by
  by_contra small
  unfold Sample.U at small
  have h : s.h ≺ₚ 1 := by actrop [small]
  have g : s.g x ≺ₚ 1 := by actrop [small]
  have k : s.k ≺ₐ 1 := by
    unfold Sample.g at g
    unfold Sample.H at he
    ctrop [g, he, p.small.inf, p.close.a p.small.lim p.safe, p.rho]
  have j0 : j x ≺ₐ 1 := by
    ctrop [k, p.err, p.rho, P_eq x, normer_ok.2.1, (parts_ρ x).1]
  have d0 : 1 ≼ₐ 2 * d x - 10 := by
    ctrop [j0, show (2 * d x - 10) ^ 2 = 64 + 4 * j x by unfold j; ring]
  by_cases hz : 1 ≼ₐ x.2 - 1
  · ctrop (mode := polylog) [h, p.high_z j0 d0 hz, p.safe.rho]
  · ctrop (mode := polylog) [g, p.high_a j0 d0 hz, p.safe.rho]

/-! ## Near the axis

Along the axis `j = z*e`, with our slowdown coordinate `b` divisible
by `e` too. This gives a bound on height by `K` and `a` after weighting
with `ρ^9`.
-/

lemma axis₀ : ρ x * cmag x ≼ₐ x.1 + |j x| := by
  have he : x.2 * e x ≼ₐ x.1 + |j x| := by ctrop [j_axis x, p.nn, p.z, p.dlim]
  have hb : x.2 * b x ≼ₐ x.1 + |j x| := by
    unfold b; ctrop [he, p.z, p.e_lim, p.nn]
  rw [cmag_prod, cmag_real, cmag_real]
  ctrop [hb, p.z, p.rho, p.nn, (parts_ρ x).2.2]

lemma axis : (ρ x) ^ 9 * cmag x ≼ₐ x.1 * (ρ x) ^ 8 + |s.k| + r * χ ^ 9 := by
  have h : (ρ x) ^ 9 * cmag x ≼ₐ x.1 * (ρ x) ^ 8 + |P x| := by
    rw [P_eq]
    ctrop [p.axis₀, ρ_nn x, p.nn, normer_ok.2.1]
  have err := p.close.1
  unfold tol at err
  ctrop [h, err, ρ_nn x, p.nn, p.small.inf, p.small.pos, χpos]

lemma rate : (ρ x) ^ 9 * (s.h - 1) ≼ₐ x.1 * (ρ x) ^ 8 + |s.k| + r * χ ^ 9 := by
  have err := p.close.2.2
  unfold tol at err
  have h1 : s.h - 1 ≼ₐ cmag x + r * χ ^ 9 := by
    rw [← sub_add_sub_cancel s.h (Pz x) 1]
    ctrop [Pz_rate p.safe.lim, err, p.small.pos, p.small.inf, cmag_nonneg x, p.rho, χpos]
  ctrop [h1, ρ_nn x, p.axis, p.nn, p.small.pos, p.rho, χpos]

lemma upper : r * (s.h - 1) < x.1 + |s.k| + χ ^ 9 := by
  rcases le_total s.h 1 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos p.small.pos.le (sub_nonpos.mpr h)).trans_lt
      (add_pos_of_nonneg_of_pos (add_nonneg p.nn (abs_nonneg _)) (pow_pos χpos _))
  · have hr : 1 ≼ₐ ρ x := by ctrop [h, p.close.h p.small.lim p.safe]
    ctrop [hr, p.rate, p.rho, p.small.inf, p.nn, χpos]

lemma saddle (ha : x.1 ≺ₚ 1) (hk : s.k ≺ₚ 1) :
    |x.2| < χ ∧ 1 / 2 < s.h := by
  have tiny : x.1 * (ρ x) ^ 8 + |s.k| ≺ₚ χ ^ 9 := by ctrop [p.rho, ha, hk, χpoly]
  have u : x.1 * (ρ x) ^ 8 + |s.k| + r * χ ^ 9 ≺ₐ χ ^ 9 := by ctrop [tiny, p.small.inf]
  have h : s.h - 1 ≺ₐ 1 := by ctrop [p.rate, u, p.safe.2, χpos]
  have hr : 1 ≼ₐ ρ x := by ctrop [h, p.close.h p.small.lim p.safe]
  refine ⟨?_, ?_⟩
  · ptrop [u, hr, p.axis, χinf, χpos]
  · have g : -(s.h - 1) < 1 / 2 := by ctrop [h]
    linear_combination g

/-! ## Aiming at the saddle

For an orbit ending at zero energy we expect tiny `k`. In the inner region,
that gives a negative sign on the a-partial, hence negligible upward drift.
And away from the arc tip we get a weighted estimate with `1-h` which
will give the precise exponential rate.
-/

lemma tiny_j (hk : s.k ≺ₚ 1) : j x ≺ₐ ρ x := by
  intro h
  exact hk (by ctrop [p.k_size h, p.safe.rho])

lemma inner (d4 : d x ≤ 4) (hk : s.k ≺ₚ 1) :
    s.a < 0 ∧ (ρ x) ^ 8 ≼ₐ s.a := by
  have hm : 2 * d x - 10 ≤ -1 := by linear_combination 2 * d4
  have hu : (ρ x) ^ 8 ≼ₐ lead x * (2 * d x - 10) := by
    have h : 1 ≤ -(2 * d x - 10) := by linear_combination hm
    ctrop [h, (lead_ok x).1]
  have ht : s.a - lead x * (2 * d x - 10) ≺ₐ (ρ x) ^ 8 := by
    have err := p.err_a
    rw [Pa_eq, ← sub_sub] at err
    ctrop [err, p.tiny_j hk, tail_hit x, p.z]
  exact ⟨shift_neg (mul_nonpos_of_nonneg_of_nonpos (lead_ok x).2.1
    (hm.trans (by norm_num))) (by ctrop [hu, ht]), by ctrop [hu, ht]⟩

lemma left (d4 : d x ≤ 4) (hz : x.2 ≤ 1 - r / 4) : r ≼ₐ ρ x := by
  have hw : r / 4 ≤ -(x.2 - 1) := by linear_combination hz
  have h₂ : 1 ≤ -(x.2 - 2) := by linear_combination hz + p.small.pos / 4
  have h₃ : 1 ≤ -((x.2 - 1) ^ 2 - 9) := by
    unfold d at d4
    linear_combination d4 + p.nn
  have he : 1 ≼ₐ e x := by unfold e; ctrop [h₂, h₃]
  have hb := (parts_ρ x).2.1
  unfold b at hb
  ctrop [hb, he, p.nn, hw, p.small.pos]

lemma aim (d4 : d x ≤ 4) (hk : s.k ≺ₚ 1) :
    s.g x < χ ^ 9 ∧ (x.2 ≤ 1 - r / 4 → s.g x + r ^ 12 * (1 - s.h) < χ ^ 9) := by
  obtain ⟨ha, hρ⟩ := p.inner d4 hk
  have hc := pow_pos χpos 9
  have k : s.k ≺ₐ χ ^ 9 := by ctrop (mode := polylog) [hk, χpoly]
  have g : s.g x ≤ s.k :=
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos p.nn ha.le)
  refine ⟨g.trans_lt (by ctrop [k, hc]), ?_⟩
  intro hz
  have rate : r ^ 12 * (1 - s.h) ≺ₐ χ ^ 9 + x.1 * (ρ x) ^ 8 := by
    rw [← neg_sub]
    ctrop [p.rate, p.left d4 hz, k, hc, p.nn, p.small.pos, p.small.inf, ρ_nn x]
  have bnd : s.k + r ^ 12 * (1 - s.h) < χ ^ 9 + x.1 * (-s.a) := by
    ctrop [rate, k, hc, p.nn, hρ, neg_pos.mpr ha]
  rwa [Sample.g, add_right_comm, ← lt_sub_iff_add_lt, sub_eq_add_neg (χ ^ 9), ← mul_neg]

lemma tests : Tests r x s :=
  ⟨p.regular, p.ring4, p.ring16, p.barrier, p.upper, p.saddle, p.aim⟩

end Probe

/-! ## At the short loop

Here `d−1` is essentially `r u.1` (the horizontal offset).
And `ρ` is comparable to `r`. So if energy is tiny, the unit vector
`u` is nearly vertical. On the lower crossing we show that energy
is increasing along the loop, at a substantial rate.
-/

structure RoundProbe (r : 𝓡) (x u : Plane) : Prop where
  small : Little r
  round : Round r x u

namespace RoundProbe
variable {r x u} (p : RoundProbe r x u)
include p

lemma pos : x.1 - 1 - r * u.1 ≺ₐ r ∧ x.2 - 1 - r * u.2 ≺ₐ r := by
  have h := p.round.2
  rw [cmag_prod, cmag_real, cmag_real, max_le_iff] at h
  change |x.1 - (1 + r * u.1)| ≤ _ ∧ |x.2 - (1 + r * u.2)| ≤ _ at h
  rw [sub_sub, sub_sub]
  exact ⟨by ctrop [h.1, p.small.inf, p.small.pos], by ctrop [h.2, p.small.inf, p.small.pos]⟩

lemma a : x.1 - 1 ≼ₐ r := by ctrop [p.pos.1, limited_real.mp p.round.lim.fst]
lemma z : x.2 - 1 ≼ₐ r := by ctrop [p.pos.2, limited_real.mp p.round.lim.snd]

lemma lower : 1 / 2 < x.1 := by
  have h : -(x.1 - 1) < 1 / 2 := by ctrop [p.a, p.small.inf]
  linear_combination h

lemma tip : (d x - 1) - r * u.1 ≺ₐ r := by
  rw [d, add_sub_right_comm, add_sub_right_comm (x.1 - 1)]
  ctrop [p.pos.1, p.z, p.small.inf]

lemma arc : d x - 1 ≼ₐ r := by ctrop [p.tip, limited_real.mp p.round.lim.fst]
lemma inside : d x < 4 := by
  have h : d x - 1 < 3 := by ctrop [p.arc, p.small.inf]
  linear_combination h

lemma outer_unit : 1 ≤ -(d x - 9) := by linear_combination p.inside

lemma outer : d x - 9 < 0 := neg_pos.mp (zero_lt_one.trans_le p.outer_unit)

lemma compare : d x - 1 ≼ₐ j x := by unfold j; ctrop [p.outer_unit]

lemma high : r ≼ₐ ρ x := by
  have h : x.2 - 1 ≼ₐ ρ x := by
    have h := (parts_ρ x).2.1
    unfold b at h
    ctrop [h, p.lower]
  have t : d x - 1 ≼ₐ ρ x := by ctrop [p.compare, (parts_ρ x).1]
  have sq := p.round.1
  unfold rsq at sq
  ctrop [p.pos.2, p.tip, h, t, sq]

lemma places : Places x :=
  ⟨p.lower, p.inside, by ctrop [p.high, p.small.lo, χpos, χinf, ρ_nn x]⟩

lemma low : ρ x ≼ₐ r := by
  have hj : j x ≼ₐ r := by
    unfold j; ctrop [p.arc, p.small.inf]
  have hx := p.places.safe.lim
  have hb : b x ≼ₐ r := by
    unfold b; ctrop [p.z, limited_real.mp hx.fst, limited_real.mp (av_e hx).limited]
  ctrop [hj, hb, (parts_ρ x).2.2]

lemma dominates (h : 1 ≼ₐ u.1) : ρ x ≼ₐ j x := by
  ctrop [h, p.tip, p.compare, p.low]

lemma lean_side (hu : u.2 < 0) (h : u.1 ≺ₐ 1) : x.2 < 1 - r / 2 := by
  have hd : u.2 + 1 ≺ₐ 1 := by
    have e : (u.2 + 1) * (1 + (-u.2)) = u.1 ^ 2 := by
      have w := p.round.1
      unfold rsq at w
      linear_combination -w
    ctrop [e, h, neg_pos.mpr hu]
  have e : x.2 - 1 - r * u.2 + r * (u.2 + 1) < r / 2 := by ctrop [p.pos.2, hd, p.small.pos]
  linear_combination e

variable {v : Plane}

lemma tangent (hv : Slope r u v) (hu : u.2 < 0) (ci : u.1 ≺ₐ 1) (si : 1 ≼ₐ u.2) :
    v.1 < 0 ∧ r ≼ₐ v.1 ∧ v.2 ≺ₐ r := by
  unfold Slope at hv
  rw [cmag_prod, cmag_real, cmag_real, max_le_iff] at hv
  change |v.1 - -r * (2 * cpi) * (-u.2)| ≤ _ ∧ |v.2 - -r * (2 * cpi) * u.1| ≤ _ at hv
  have π : 1 ≼ₐ cpi ∧ cpi ≼ₐ 1 := ⟨by ptrop, by ptrop⟩
  have g : -r * (2 * cpi) * (-u.2) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos p.small.pos)
      (mul_pos zero_lt_two cpi_pos)) (neg_pos.mpr hu)
  have hg : r ≼ₐ -r * (2 * cpi) * (-u.2) := by ctrop [si, π]
  exact ⟨shift_neg g.le (by ctrop [hg, p.small.pos, hv.1, p.small.inf]),
    by ctrop [hg, hv.1, p.small.inf], by ctrop [p.small.inf, p.small.pos, hv.2, ci, π]⟩

variable {s : Sample} (q : Probe r x s)
include q

lemma substantial (h : ρ x ≼ₐ j x) : r ^ 10 ≺ₐ s.H x := by
  unfold Sample.H
  ctrop [q.k_size h, p.high, p.lower, p.small.inf, p.small.pos]

lemma sign (h : 1 / 2 ≤ u.1) : s.H x < -(r ^ 10) := by
  have hh := p.dominates (by ctrop [h])
  have hx : j x < 0 := by
    have d1 : 0 < d x - 1 :=
      shift_pos (mul_nonneg p.small.pos.le (by ctrop [h]))
        (show (d x - 1) - r * u.1 ≺ₐ r * u.1 by ctrop [p.tip, h])
    exact mul_neg_of_pos_of_neg d1 p.outer
  exact neg_strict (mul_neg_of_pos_of_neg (by ctrop [p.lower]) (q.k_neg hh hx)) (p.substantial q hh)

lemma opp (h : u.1 ≤ -(1 / 2)) : r ^ 10 < s.H x := by
  have h' : 1 / 2 ≤ -u.1 := by linear_combination h
  have hh := p.dominates (by ctrop [h'])
  have d1 : d x - 1 < 0 :=
    shift_neg (mul_nonpos_of_nonneg_of_nonpos p.small.pos.le (h.trans (by norm_num)))
      (show (d x - 1) - r * u.1 ≺ₐ r * u.1 by ctrop [p.tip, h'])
  have g : 0 < s.H x :=
    mul_pos (by ctrop [p.lower]) (q.k_pos hh
      (mul_pos_of_neg_of_neg d1 p.outer))
  ctrop [g, p.substantial q hh]

lemma height (hk : s.k ≺ₚ 1) : s.g x < 0 ∧ (ρ x) ^ 8 ≼ₐ s.g x := by
  obtain ⟨hn, ha⟩ := q.inner p.inside.le hk
  have he : s.g x - x.1 * s.a ≺ₐ x.1 * s.a := by
    rw [Sample.g, add_sub_cancel_right]
    ctrop (mode := polylog) [hk, ha, p.lower, q.safe.rho]
  exact ⟨shift_neg (mul_neg_of_pos_of_neg (by ctrop [p.lower]) hn).le he,
    by ctrop [he, p.lower, ha]⟩

lemma start : Start r x s u v where
  low := by
    unfold Sample.H
    ctrop [q.close.k p.small.lim q.safe, p.low, p.small.pos, p.small.inf, q.a]
  sign := p.sign q
  opp := p.opp q
  crossing hs he := by
    have hk : s.k ≺ₚ 1 := by unfold Sample.H at he; ctrop [p.lower, he]
    have ci : u.1 ≺ₐ 1 := fun h => q.tiny_j hk (p.dominates h)
    have si : 1 ≼ₐ u.2 := by
      have sq := p.round.1
      unfold rsq at sq
      ctrop [sq, ci]
    rcases lt_or_ge u.2 0 with hu | hu
    · refine Or.inr ⟨hu, p.lean_side hu ci, ?_⟩
      obtain ⟨hn, hv, hz⟩ := p.tangent hs hu ci si
      obtain ⟨hg, gb⟩ := p.height q hk
      change r ^ 10 < s.g x * v.1 + s.h * (x.1 * v.2)
      rw [← sub_lt_iff_lt_add]
      ctrop [q.close.h p.small.lim q.safe, hz, hv, q.a, gb, p.high, p.small.inf,
        mul_pos_of_neg_of_neg hg hn]
    · exact Or.inl ⟨by ctrop [si, hu], sub_pos.mp (shift_pos (mul_nonneg p.small.pos.le hu)
        (by ctrop [p.pos.2, si]))⟩

end RoundProbe

end

/-- Choose a small fat radius bound at the start of the argument.
All fat circle radii up to this bound can be used. -/
theorem exists_radius :
    ∃ n, ∀ [Scale] r, r ∈ Ioc (0 : 𝓡) (Sat.radius .arch n) → 1 ≼ₐ r → Radius r := by
  apply of_little
  intro sc r h x s u v
  refine ⟨fun f g => Probe.tests ⟨h, f, g⟩, fun rd => ?_⟩
  have p : RoundProbe r x u := ⟨h, rd⟩
  exact ⟨p.places, fun g => p.start ⟨h, p.places.safe, g⟩⟩

end HarmonicTransfer.Meridian.Neck

end

end OAI.MathematicalPhysics.NavierStokes
