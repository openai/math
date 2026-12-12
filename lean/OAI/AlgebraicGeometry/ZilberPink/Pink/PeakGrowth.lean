module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PeakCoefficients

/-!
# Peak polynomial growth
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set OAI.NumberTheory.Transcendence.MumfordTate PurePeriod Filter Topology

variable {s : PureDomain} {L : FlagLine s}

open scoped Matrix.Norms.Operator

lemma size_continuous (s : PureDomain) : Continuous s.size :=
  (continuous_const.add s.continuous.norm).add (s.continuous.comp continuous_inv).norm

namespace PeakCoefficients
variable (p : PeakCoefficients L)

lemma shell (B : ℝ) (h : ∀ k : s.G, k • s.o = s.o → s.size k < B) :
    ∃ d : ℕ, ∀ g, B ≤ s.size g → s.size g ≤ B^2 → s.size g ≤ p.height g ^ d := by
  let K := s.size ⁻¹' Icc B (B^2)
  have c : IsCompact K :=
    (s.compact (B^2)).of_isClosed_subset (isClosed_Icc.preimage (size_continuous s)) fun g hg =>
      ⟨(s.norm_le_size g).trans hg.2,
        (s.norm_le_size _).trans ((s.size_inv g).le.trans hg.2)⟩
  by_cases n : K.Nonempty
  · obtain ⟨g,t,m⟩ := c.exists_isMinOn n p.height_cont.continuousOn
    obtain ⟨d,r⟩ := pow_unbounded_of_one_lt (B^2)
      ((p.bound g).2 fun e => (h g e).not_ge t.1)
    exact ⟨d,fun k l u => (u.trans r.le).trans
      (pow_le_pow_left₀ (norm_nonneg _) (m (show k ∈ K from ⟨l,u⟩)) _)⟩
  · exact ⟨0,fun g l u => (n ⟨g,l,u⟩).elim⟩

lemma grow :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ g, s.size g ≤ C * p.height g ^ d := by
  obtain ⟨B,hB⟩ : ∃ B, ∀ k : s.G, k • s.o = s.o → s.size k < B := by
    obtain ⟨C,h⟩ := gauge_bound (s.positive s.o)
    exact ⟨C+1,fun k e => lt_of_le_of_lt
      ((s.size_eq k).le.trans (h _ (by simpa only [e] using s.gauge_smul k s.o)))
      (lt_add_one _)⟩
  have e := hB 1 (one_smul _ _)
  have b := (s.two_le_size 1).trans e.le
  have pos := zero_le_two.trans b
  obtain ⟨d,r⟩ := p.shell B hB
  refine ⟨B*B,d,mul_nonneg pos pos,fun g => ?_⟩
  obtain ⟨y,t,lim,sq,sym⟩ := p.rays (g • s.o)
  obtain ⟨n,hn⟩ := (((size_continuous s).tendsto 1).comp lim).eventually
    (gt_mem_nhds e) |>.exists
  let P i := B ≤ s.size (y i) → s.size (y i) ≤ p.height (y i) ^ d
  have key : P 0 := by
    refine Nat.decreasingInduction (motive := fun i _ => P i)
      (fun i _ ih h => ?_) (fun h => False.elim (not_lt_of_ge h hn)) (Nat.zero_le n)
    have step : s.size (y i) ≤ s.size (y (i+1))^2 := by
      rw [pow_two]
      exact (congrArg s.size (sq i)).ge.trans (s.size_mul ..)
    rcases le_total (s.size (y (i+1))) B with small|big
    · exact r _ h (step.trans (pow_le_pow_left₀ (s.size_nonneg _) small _))
    · refine (step.trans (pow_le_pow_left₀ (s.size_nonneg _) (ih big) _)).trans ?_
      rw [pow_right_comm]
      exact pow_le_pow_left₀ (sq_nonneg _)
        ((p.doubles (sym _)).trans (congrArg p.height (sq i)).le) _
  have w : ((y 0)⁻¹ * g) • s.o = s.o := by rw [mul_smul,← t,inv_smul_smul]
  rw [← p.height_eq t,mul_assoc]
  calc
    _ = s.size (y 0 * ((y 0)⁻¹ * g)) := by rw [mul_inv_cancel_left]
    _ ≤ B * s.size (y 0) := (s.size_mul ..).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hB _ w).le (s.size_nonneg _))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ pos
      rcases le_total (s.size (y 0)) B with a | a
      · exact a.trans (le_mul_of_one_le_right pos (one_le_pow₀ (p.bound _).1))
      · exact (key a).trans (le_mul_of_one_le_left (pow_nonneg (norm_nonneg _) _)
          (one_le_two.trans b))

def peak : Peak L where
  c := p.c
  one := p.one
  le g := (p.bound g).1
  strict g := (p.bound g).2
  growth := p.grow
