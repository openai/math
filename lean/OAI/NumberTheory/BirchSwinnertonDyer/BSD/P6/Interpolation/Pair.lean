module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Order
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Peer


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set

open Common
open scoped Topology ComplexOrder


/-- Exact order and absolute leading coefficient. -/
def Goal (E : EC ℚ) : Prop :=
  E.analyticRank = E.rank ∧ ‖E.leadingCoeff‖ = E.B

/-- Hence also the exact (signed) leading coefficient under
nonvanishing to the right. -/
theorem Goal.hasLead_of_nonzero {E : EC ℚ} (h : Goal E)
    (hn : ∀ z : ℂ, 1 < z.re → E.entireL z ≠ 0) :
    HasLead (fun z => E.entireL (1+z)) E.rank E.B := by
  obtain ⟨hl,hp⟩ := E.hasLead_of_nonzero hn
  rw [← h.1, ← h.2, show (↑‖_‖ : ℂ) = _ from RCLike.norm_of_nonneg' hp.le]
  exact hl

/-- Two geometrically isogenous curves of ranks zero and one;
for the latter, also have an auxiliary rank-zero twist.
(This hypothesis is automatic globally. Locally to a one- or
two-twist argument we use a witness already among the curves.) -/
structure Coupled (F G : EC ℚ) : Prop where
  geom : F.GeomIsogenous G.toGS
  zero : F.rank = 0
  one : G.rank = 1
  peer : G.HasPeer

theorem Coupled.of_twin {F G : EC ℚ} (t : F.Twin G) (hf : F.rank = 0) (hg : G.rank = 1) :
    Coupled F G :=
  ⟨t.geom,hf,hg,F,t.symm,hf⟩


/-- Both rank-zero directions and coefficient. -/
structure RankZero : Prop where
  zero : ∀ E : EC ℚ, E.entireL 1 ≠ 0 → E.rank = 0
  goal : ∀ E : EC ℚ, E.rank = 0 → Goal E

theorem RankZero.of (zero : ∀ E : EC ℚ, E.entireL 1 ≠ 0 → E.rank = 0)
    (h : ∀ E : EC ℚ, E.rank = 0 → E.entireL 1 ≠ 0 ∧ ‖E.entireL 1‖ = E.B) :
    RankZero := by
  refine ⟨zero,fun E hr => ?_⟩
  obtain ⟨hn,he⟩ := h E hr
  have h0 := E.analyticRank_eq_zero.mpr hn
  exact ⟨h0.trans hr.symm, by simpa [EC.leadingCoeff, h0]⟩

def defect (E : EC ℚ) : ℝ :=
  ‖E.leadingCoeff‖ / E.B

theorem goal_iff_defect (E : EC ℚ) :
    Goal E ↔ E.analyticRank = E.rank ∧ defect E = 1 := by
  have h := norm_ne_zero_iff.mpr E.leadingCoeff_ne
  by_cases h0 : E.B = 0
  · simp only [Goal,h0,h,defect,div_zero,zero_ne_one]
  rw [Goal, defect, div_eq_one_iff_eq h0]

theorem Goal.defect_eq {E : EC ℚ} (h : Goal E) : defect E = 1 :=
  ((goal_iff_defect _).mp h).2

section

variable {ι : Type*} [Fintype ι]

def gap (E : ι → EC ℚ) (n : ι → ℤ) : ℤ :=
  ∑ i, (E i).rank * n i

def an (E : ι → EC ℚ) (n : ι → ℤ) : ℤ :=
  ∑ i, (E i).analyticRank * n i

def lead (E : ι → EC ℚ) (n : ι → ℤ) : ℂ :=
  ∏ i, (E i).leadingCoeff ^ n i

/-- Correct order and absolute coefficient for an Euler quotient.
Usually applied when the ranks match: gap zero. -/
structure Verified (E : ι → EC ℚ) (n : ι → ℤ) : Prop where
  order : an E n = gap E n
  norm_eq : ‖lead E n‖ = ∏ i, ((E i).B) ^ n i

variable (E : ι → EC ℚ) (n : ι → ℤ)

lemma lead_ne : lead E n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (E i).leadingCoeff_ne

lemma Verified.defect_eq {E : ι → EC ℚ} {n : ι → ℤ} (h : Verified E n) :
    ∏ i, defect (E i) ^ n i = 1 := by
  simp only [defect,div_zpow,Finset.prod_div_distrib,← h.norm_eq]
  rw [div_eq_one_iff_eq (norm_ne_zero_iff.mpr (lead_ne E n))]
  simp [lead]

end

/-- The comparison on a particular quotient. By
`Verified.extends_of_gap_eq_zero` (in `Signed`) this gives
even the exact signed quotient result for the four terms. -/
structure PairComparison (E T F G : EC ℚ) (r : ℕ) : Prop where
  gap_eq_zero : gap ![E,T,F,G] ![1,-1,r,-(r:ℤ)] = 0
  verified : Verified ![E,T,F,G] ![1,-1,r,-(r:ℤ)]

/-- Relative quotient input: for
`L(E)/L(T) · (L(F)/L(G))^r`, a quotient across
matched geom. isogeny types and of total rank zero, the analytic orders cancel
and leading coefficients give the quotient of B values. -/
structure PairLaw : Prop where
  comp : ∀ (E T F G : EC ℚ) (r : ℕ),
    E.HasPeer → T.HasPeer → F.HasPeer → G.HasPeer →
    E.GeomIsogenous T.toGS → F.GeomIsogenous G.toGS →
    E.rank + r * F.rank = T.rank + r * G.rank →
    PairComparison E T F G r

variable {F G E T T₀ T₁ : EC ℚ}

namespace PairComparison

variable {r : ℕ} (c : PairComparison E T F G r)
include c

theorem ranks : E.rank + r * F.rank = T.rank + r * G.rank := by
  have h := c.gap_eq_zero
  simp [gap,Fin.sum_univ_succ] at h
  zify; linarith

theorem orders : E.analyticRank + r * F.analyticRank = T.analyticRank + r * G.analyticRank := by
  have h := c.verified.order.trans c.gap_eq_zero
  simp [an,Fin.sum_univ_succ] at h
  zify; linarith

theorem coeff : defect E * defect F ^ r = defect T * defect G ^ r := by
  have h : defect E * defect F ^ r / (defect T * defect G ^ r) = 1 := by
    convert c.verified.defect_eq using 1
    simp [Fin.prod_univ_succ, div_eq_mul_inv]; ring
  apply (div_eq_one_iff_eq ?_).mp h
  intro hm
  simp [hm] at h

end PairComparison

/-- Transfer through a comparison. -/
theorem PairComparison.goal {r : ℕ} (c : PairComparison E T F G r)
    (ht : Goal T) (hf : Goal F) (hg : Goal G) : Goal E := by
  have hr := c.ranks
  have ho := c.orders
  have hc := c.coeff
  rw [ht.1,hf.1,hg.1,← hr] at ho
  exact (goal_iff_defect _).mpr ⟨add_right_cancel ho, by
    simpa [hf.defect_eq, ht.defect_eq, hg.defect_eq] using hc⟩

namespace PairLaw

variable (h : PairLaw) (z : RankZero)
include h

/-- A useful comparison with a fixed pair. -/
theorem compare (p : Coupled F G)
    (he : E.GeomIsogenous T.toGS) (hp : E.HasPeer) (ht : T.rank = 0) :
    PairComparison E T F G E.rank :=
  h.comp E T F G E.rank hp (EC.hasPeer_zero ht) (EC.hasPeer_zero p.zero) p.peer
    he p.geom (by simp [p.zero,p.one,ht])

private theorem slope (p : Coupled F G) (he : E.Twin T) (ht : T.rank = 0)
    (hr : T.analyticRank = 0) :
    E.rank * ((G.analyticRank : ℤ) - F.analyticRank) = E.analyticRank := by
  have c := (h.compare p he.geom ⟨_,he,ht⟩ ht).orders
  rw [hr,zero_add] at c
  zify at c
  linarith

/-- Recover rank equality from the two twists, with *no*
calibration of individual coefficients. -/
theorem via_ranks (p : Coupled F G)
    (he₀ : E.Twin T₀) (ht : T₀.rank = 0) (hr₀ : T₀.analyticRank = 0)
    (he₁ : E.Twin T₁) (hr₁ : T₁.analyticRank = 1) :
    Coupled T₀ T₁ ∧ E.analyticRank = E.rank := by
  have hg := he₀.symm.trans he₁
  have a := h.slope p hg.symm ht hr₀
  rw [hr₁,Nat.cast_one] at a
  have hs : T₁.rank = 1 := by
    apply Nat.eq_one_of_dvd_one
    zify
    exact ⟨_,a.symm⟩
  rw [hs,Nat.cast_one,one_mul] at a
  exact ⟨Coupled.of_twin hg ht hs, by simpa [a] using (h.slope p he₀ ht hr₀).symm⟩

include z

private theorem apply_pair (p : Coupled F G) (hg : Goal G)
    (he : E.GeomIsogenous T.toGS) (hp : E.HasPeer) (ht : T.rank = 0) : Goal E :=
  (h.compare p he hp ht).goal (z.goal _ ht) (z.goal _ p.zero) hg

/-- One twist. -/
theorem via_one (p : Coupled F G) (hg : Goal G)
    (he : E.Twin T) (ht : T.rank = 0) : Goal E :=
  h.apply_pair z p hg he.geom ⟨_,he,ht⟩ ht

/-- Calibrate any second pair:
`T₁ · F` compared to `T₀ · G`. -/
theorem calibrate (p : Coupled F G) (hg : Goal G)
    (t : Coupled T₀ T₁) : Goal T₀ ∧ Goal T₁ :=
  ⟨z.goal _ t.zero, h.apply_pair z p hg t.geom.symm t.peer t.zero⟩

/-- Two twists.
For rank r, compare `L(E) · L(T₀)^{r−1} / L(T₁)^r`
after calibration.
-/
theorem via_two (p : Coupled F G) (hg : Goal G)
    (he : E.Twin T₀) (t : Coupled T₀ T₁) :
    Goal E ∧ Goal T₀ ∧ Goal T₁ := by
  have cal := h.calibrate z p hg t
  refine ⟨?_,cal⟩
  by_cases h0 : E.rank = 0
  · -- `L(E)/L(T₀)`
    exact h.via_one z t cal.2 he t.zero
  exact (h.comp E T₁ T₀ T₁ (E.rank-1)
    ⟨_,he,t.zero⟩ t.peer (EC.hasPeer_zero t.zero) t.peer (he.geom.trans t.geom) t.geom
    (by simp [t.zero,t.one]; omega)).goal cal.2 cal.1 cal.2

end PairLaw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
