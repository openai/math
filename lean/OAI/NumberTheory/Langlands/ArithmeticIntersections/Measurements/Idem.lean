module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileTools

/-!
# Idempotent lifting lemma

A linear profile bound on the first digit implies the same bound through
any number of digits, for idempotents. We construct modified lifts with
good profiles up to any cap with an arbitrarily small error: improve
the cap one step at a time by projecting to a halfspace and lifting
there via scalar rectangularity. A large p-power then gives the result.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open ArithmeticGeometry.Langlands

open DigitRing MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace DigitRing

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]
local notation "R" => DigitRing p A

variable [DigitRing.Laws p A]

lemma clear_bracket {x : R} {r : ℚ}
    (h : ENNReal.ofReal (r * Real.log p) ≤ depth 1 x) :
    ∃ (y z : R), x = boxBracket p r • y + p * z := by
  rw [depth_rect, boxRect, pow_one, boxPair, Ideal.map_span,
    Set.image_insert_eq, Set.image_singleton, map_natCast, Ideal.mem_span_pair] at h
  obtain ⟨z,y,h⟩ := h
  exact ⟨y,z, by rw [← h, Algebra.smul_def, mul_comm z, add_comm, mul_comm y]⟩

lemma bracket_bound (k : ℕ) (r : ℚ) (y : R) :
    ENNReal.ofReal (r * Real.log p) ≤ depth k (boxBracket p r • y) := by
  rw [depth_bracket]
  exact le_self_add

end DigitRing

namespace DigitCutData

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]
variable {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (S : DigitCutData p E A)
local notation "R" => DigitRing p A
local notation "P" => S.digitCuts

variable [DigitRing.Laws p A] [S.CutsLaws] {k : ℕ} {v : E}

lemma profile_cap_pow [S.GuardLaw] {x : R} {c d : ℝ}
    (hx : ∀ q, ENNReal.ofReal (min c (⟪v,q⟫ - d)) ≤ S.digitProfile k x q)
    (n : ℕ) :
    ∀ q, ENNReal.ofReal (min c (⟪v,q⟫ - n*d)) ≤ S.digitProfile k (x ^ n) q := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero]
    intro q
    exact (ENNReal.ofReal_le_ofReal (min_le_right ..)).trans
      ((S.mem_digitBound k v _).mp (S.digitBound k v).one_mem q)
  | succ n ih =>
    let g (q) := max 0 (⟪v,q⟫ - d)
    have hg : PolyGuard g := .sup
      (by simpa using PolyGuard.linear (0 : E))
      (.affine v (-d))
    intro q
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    apply S.guard_mul hg
    · intro z
      refine (ENNReal.ofReal_le_ofReal ?_).trans (ih z)
      dsimp [g]
      rw [inner_sub_right]
      refine le_min ((sub_le_self _ (le_max_left ..)).trans (min_le_left ..))
        ((sub_le_sub (min_le_right ..) (le_max_right ..)).trans ?_)
      linarith
    · intro z
      dsimp [g]
      rcases max_choice 0 (⟪v,z⟫ - d) with h|h
      · rw [h, ENNReal.ofReal_of_nonpos (min_le_right ..)]
        exact bot_le
      · rw [h]
        exact (ENNReal.ofReal_le_ofReal (min_le_min (min_le_left ..) le_rfl)).trans (hx z)

variable [S.LocalLaws]

lemma exists_lift_cap {x : R}
    (h : ∀ q, ENNReal.ofReal ⟪v,q⟫ ≤ S.digitProfile 1 x q)
    (k : ℕ) (r : ℚ) {d : ℝ} (hd : d = r * Real.log p) (dp : 0 < d)
    (n : ℕ) :
    ∃ y : R, (p : R) ∣ x-y ∧
      ∀ q, ENNReal.ofReal (min (n*d) (⟪v,q⟫ - d)) ≤ S.digitProfile k y q := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact ⟨x, by simp, fun _ => by rw [ENNReal.ofReal_of_nonpos (min_le_left ..)]; exact bot_le⟩
  | succ n ih =>
    obtain ⟨y, hy, hyp⟩ := ih
    let c := (n.succ : ℝ) * d
    have cp : 0 < c := by unfold c; positivity
    let C := Cell.halfCell (-v) (-c) (neg_ne_zero.mpr cp.ne')
    have cm (q : E) : q ∈ C ↔ c < ⟪v,q⟫ := by
      rw [Cell.mem_halfCell, inner_neg_left, neg_lt_neg_iff]
    let s : ℚ := n.succ * r
    have cs : c = s * Real.log p := by simp [c,s,hd,mul_assoc]
    have dep : ENNReal.ofReal (s * Real.log p) ≤ depth 1 ((P).proj C y) := by
      rw [← cs]
      apply S.le_depth_proj_of_forall
      intro q hq
      rw [← S.digitProfile_congr 1 q (by simpa using hy)]
      exact (ENNReal.ofReal_le_ofReal ((cm q).mp hq).le).trans (h q)
    obtain ⟨u,z,hz⟩ := clear_bracket dep
    refine ⟨y - (P).proj C y + boxBracket p s • u, ?_, fun q => ?_⟩
    · rw [hz, show x - _ = (x-y) + p*z by abel]
      exact dvd_add hy (dvd_mul_right ..)
    refine (le_min ?_ ?_).trans (S.digitProfile_add ..)
    · by_cases hq : q ∈ C
      · rw [S.digitProfile_top_of_proj_zero k (by
            rw [map_sub, CellCuts.proj_proj, inf_idem, sub_self]) hq]
        exact le_top
      · have lo : ⟪v,q⟫ - d ≤ n*d := by
          have := not_lt.mp (mt (cm q).mpr hq)
          unfold c at this
          rw [Nat.cast_succ, add_mul] at this
          linarith
        specialize hyp q
        rw [min_eq_right lo] at hyp
        exact (ENNReal.ofReal_le_ofReal (min_le_right ..)).trans <|
          (le_min hyp (hyp.trans (S.digitProfile_le_proj ..))).trans (S.digitProfile_sub ..)
    · exact (ENNReal.ofReal_le_ofReal ((min_le_left ..).trans cs.le)).trans
        ((bracket_bound k s u).trans (S.depth_le_digitProfile_self ..))

theorem prove_idem [S.GuardLaw] : S.IdemLaw where
  profile_of_idem {v x} hx h k q := by
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have logp := Real.log_pos hp
    have ne : p^k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    have ck : (0 : ℝ) < ((p^k : ℕ) : ℝ) := by positivity
    refine ofReal_le_by_lt fun b _ hb => ?_
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (div_pos (div_pos (sub_pos.mpr hb) ck) logp)
    let d := (r : ℝ) * Real.log p
    have dp : 0 < d := mul_pos hr logp
    have hi : b ≤ ⟪v,q⟫ - (p^k : ℕ) * d :=
      le_sub_comm.mp ((lt_div_iff₀' ck).mp ((lt_div_iff₀ logp).mp hr')).le
    obtain ⟨n,hn⟩ := exists_nat_gt (b / d)
    obtain ⟨y,hy,hyp⟩ := S.exists_lift_cap h k r rfl dp n
    have dvd := dvd_sub_pow_of_dvd_sub hy k
    rw [hx.pow_eq ne] at dvd
    rw [S.digitProfile_congr k q ((pow_dvd_pow _ k.le_succ).trans dvd)]
    exact (ENNReal.ofReal_le_ofReal (le_min ((div_lt_iff₀ dp).mp hn).le hi)).trans
      (S.profile_cap_pow hyp (p^k) q)

end DigitCutData
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
