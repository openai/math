module

public import OAI.NumberTheory.BSD.C04.Slot.Parts
public import OAI.NumberTheory.BSD.C04.Slot.Defs
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

open scoped Classical

namespace OAI.NumberTheory.BSD.Box

structure Chop (B C D : Box) : Prop where
  left_h : C.h = B.h
  right_h : D.h = B.h
  lo : C.band.lo = B.band.lo
  mid : C.band.hi = D.band.lo
  hi : D.band.hi = B.band.hi

namespace Chop

variable {B C D : Box} (c : B.Chop C D)
include c

theorem parts : Band.Parts {C.band, D.band} B.band.lo B.band.hi := by
  rw [← c.lo, ← c.hi]
  have h := Band.Parts.singleton C.band
  rw [c.mid] at h
  simpa using h.union (Band.Parts.singleton D.band)

theorem left : C ≤ B := ⟨c.parts.sub (by simp), c.left_h.le⟩

theorem right : D ≤ B := ⟨c.parts.sub (by simp), c.right_h.le⟩

theorem apart : C.Apart D := Or.inl c.mid.le

theorem onBand_left : B.onBand C.band = C :=
  Box.ext rfl c.left_h.symm

theorem onBand_right : B.onBand D.band = D :=
  Box.ext rfl c.right_h.symm

theorem m_add : C.m + D.m = B.m := by
  simp [m, Band.ell, c.left_h, c.right_h, c.mid, c.hi, c.lo]
  ring

theorem M_add : C.M + D.M = B.M := by
  simp [M, Band.lower, Band.upper, c.left_h, c.right_h, c.mid, c.hi, c.lo]
  ring

end Chop

variable {P : Box → Prop}

theorem of_parts {B : Box} {s : Finset Band} (h : Band.Parts s B.band.lo B.band.hi)
    (small : ∀ I ∈ s, P (B.onBand I))
    (step : ∀ A C D : Box, A.Chop C D → P C → P D → P A) : P B := by
  obtain ⟨⟨lo, hi, ltB, leB⟩, r, hr⟩ := B
  change Band.Parts s lo hi at h
  change ∀ I ∈ s, P ⟨I, r, hr⟩ at small
  induction h using Band.Parts.induction with
  | empty => exact False.elim (lt_irrefl _ ltB)
  | snoc I t ht ih =>
    have hI := small I (by simp)
    rcases ht.le.eq_or_lt with he | hl
    · subst lo
      exact hI
    · have leL := (sub_le_sub_right I.lt.le lo).trans leB
      refine step _ _ _ ?_ (ih hl leL (fun J hJ => small J (by simp [hJ]))) hI
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem induct_small {δ : ℝ} (h : 0 < δ) (B : Box)
    (small : ∀ B : Box, B.band.ell ≤ δ → P B)
    (step : ∀ B C D : Box, B.Chop C D → P C → P D → P B) :
    P B := by
  obtain ⟨s, hs, hsm⟩ := Band.exists_parts_small B.band.lt.le h
  exact of_parts hs (fun I hi => small _ (hsm I hi)) step

theorem induct_freq {δ : ℝ} (h : 0 < δ) (B : Box)
    (small : ∀ B : Box, B.band.upper - B.band.lower ≤ δ → P B)
    (step : ∀ B C D : Box, B.Chop C D → P C → P D → P B) :
    P B := by
  obtain ⟨s, hs, hsm⟩ := Band.exists_parts_freq B.band.lt.le h
  exact of_parts hs (fun I hi => small _ (hsm I hi)) step

theorem induct_ratio {k : ℝ} (h : 1 < k) (B : Box)
    (small : ∀ B : Box, B.band.upper < k * B.band.lower → P B)
    (step : ∀ B C D : Box, B.Chop C D → P C → P D → P B) :
    P B := by
  have hk := Real.log_pos h
  refine induct_small (by positivity : 0 < Real.log k / 2) _ (fun B hB => small _ ?_) step
  rw [← div_lt_iff₀ B.band.lower_pos, ← B.band.exp_ell]
  simpa only [Real.exp_log (zero_lt_one.trans h)] using
    Real.exp_lt_exp.mpr (hB.trans_lt (half_lt_self hk))

end OAI.NumberTheory.BSD.Box

open Filter Topology

namespace OAI.NumberTheory.BSD.Induce

structure Launch (B : Box) (δ k : ℝ) (p : Nat.Primes) (C : Box) (d t q : ℝ) : Prop where
  thin : C.h ≤ δ
  duration : 0 < d
  exponent : 0 < t
  ratio : 0 < q
  mass : C.m = q * B.m
  cross : CrossSpec p d B C
  depth : C.depthLo p t = d
  cost : B.band.upper * t ≤ k * (q * d)

variable {B : Box} {δ k : ℝ}

private theorem choose_q (hδ : 0 < δ) (h : B.band.upper < k * B.band.lower) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ q * B.h < δ ∧
      B.band.upper < (1 - q) * (k * B.band.lower) := by
  have t : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact Eventually.exists <|
    (show ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q from self_mem_nhdsWithin).and <|
    (t.eventually (gt_mem_nhds zero_lt_one)).and <|
    (((t.mul_const B.h).eventually (gt_mem_nhds (by simpa using hδ : (0 : ℝ) * B.h < δ)))).and <|
    (((t.const_sub 1).mul_const (k * B.band.lower)).eventually
      (lt_mem_nhds (by simpa using h : B.band.upper < (1 - 0) * (k * B.band.lower))))

variable {pr : Set Nat.Primes}

private theorem choose_p (hpr : pr.Infinite) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hg : B.band.upper < (1 - q) * (k * B.band.lower)) (N : ℝ) :
    ∃ p : pr,
      B.band.upper * (q + (1 - q) / (p.val.val : ℝ)) ≤ (1 - q) * (k * B.band.lower) * q ∧
      N < q * ((1 - q) * (B.h * B.band.lower) * logp p) := by
  have := hpr.to_subtype
  have t : Tendsto (fun p : pr => (p.val.val : ℝ)) cofinite atTop := by
    refine tendsto_natCast_atTop_atTop.comp (f := fun p : pr => p.val.val) ?_
    rw [← Nat.cofinite_eq_atTop]
    exact (Subtype.val_injective.comp Subtype.val_injective).tendsto_cofinite
  refine Eventually.exists (f := cofinite) (Eventually.and ?_ ?_)
  · exact (((t.const_div_atTop (1 - q)).const_add q).const_mul B.band.upper).eventually
      (ge_mem_nhds (by rw [add_zero]; exact mul_lt_mul_of_pos_right hg hq))
  · exact (((Real.tendsto_log_atTop.comp t).const_mul_atTop
      (mul_pos (sub_pos.mpr hq') (mul_pos B.pos B.band.lower_pos))).const_mul_atTop hq).eventually
        (eventually_gt_atTop N)

theorem exists_launch (hpr : pr.Infinite) (hδ : 0 < δ)
    (h : B.band.upper < k * B.band.lower) (N : ℝ) :
    ∃ p : pr, ∃ C d t q, Launch B δ k p C d t q ∧ N < q * d := by
  obtain ⟨q, hq, hq', hqd, hg⟩ := choose_q hδ h
  obtain ⟨p, hp, hN⟩ := choose_p hpr hq hq' hg N
  have hl := logp_pos p
  have hp1 : (1 : ℝ) < p.val.val := by exact_mod_cast p.val.property.one_lt
  let C : Box := ⟨B.band.shift (logp p), q * B.h, mul_pos hq B.pos⟩
  have hc : C.band.lower = B.band.lower * p.val.val := by simp [C, Band.shift_lower, exp_logp]
  refine ⟨p, C, _, (q + (1 - q) / (p.val.val : ℝ)) * (B.h * logp p), q,
    ⟨hqd.le, ?_, ?_, hq, ?_, ?_, ?_, ?_⟩, hN⟩
  · cash only [hq', hl, B.pos, B.band.lower_pos]
  · cash only [hq, hq', hp1, B.pos, hl]
  · simp [C, Box.m, mul_assoc]
  · refine ⟨1, by simp [C], ?_, ?_⟩
    · exact mul_lt_of_lt_one_left B.pos hq'
    · rw [show C.h = q * B.h from rfl, hc,
        min_eq_left (le_mul_of_one_le_right B.band.lower_pos.le hp1.le)]
      cash only
  · rw [Box.depthLo, hc, show C.h = q * B.h from rfl]
    cash only [hp1]
  · cash only [hp, B.pos, hl]

theorem le_via_launch (hpr : pr.Infinite) (hδ : 0 < δ)
    (h : B.band.upper < k * B.band.lower) {a b : ℝ} (K : ℝ)
    (test : ∀ (p : pr) C d t q, Launch B δ k p C d t q → (q * d) * a ≤ (q * d) * b + K) :
    a ≤ b := by
  by_contra! hab
  obtain ⟨p, C, d, t, q, l, hl⟩ := exists_launch hpr hδ h (K / (a - b))
  cash only [hab, hl, test p C d t q l]

end OAI.NumberTheory.BSD.Induce
