module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cubby.Sep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.ArcBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.Score

/-!
# Minute-discretized age scores

Age is read in units 1/P with upward rounding using the tiny arc
error as mesh in the age variable.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open _root_.CategoryTheory CategoryTheory P2 P2.H SharedCat

variable {k : Knob}

namespace Stage

variable (s : Stage k)

/-- Ratio of age for a level of its discretized score. -/
def dawnRatio (x : ℝ) : unitInterval :=
  ⟨min 1 (⌈x * s.P / s.arcErr⌉₊ * s.arcErr),
    le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) s.arcErr_pos.le),
    min_le_left _ _⟩

lemma dawnRatio_zero : s.dawnRatio 0 = 0 := by
  ext
  simp [dawnRatio]

lemma dawnRatio_mono : Monotone s.dawnRatio := by
  intro x y he
  show min (1:ℝ) _ ≤ min 1 _
  apply min_le_min_left
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.ceil_mono
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he s.P_pos.le) s.arcErr_pos.le)))
      s.arcErr_pos.le

lemma dawnRatio_one : s.dawnRatio (1/s.P) = 1 := by
  apply Subtype.ext
  change min (1:ℝ) _ = 1
  rw [div_mul_cancel₀ _ s.P_pos.ne']
  exact min_eq_left ((div_le_iff₀ s.arcErr_pos).mp (Nat.le_ceil _))

lemma dawnRatio_fit : ∃ S, SimpleScore.Fits s.dawnRatio S := by
  refine ⟨(Finset.range (⌈1/s.arcErr⌉₊ + 1)).image (fun n : ℕ => (n:ℝ) * s.arcErr / s.P), ?_⟩
  intro x y he hxy
  apply le_antisymm (s.dawnRatio_mono he)
  by_cases hx : x ≤ 1/s.P
  · let n := ⌈x * s.P / s.arcErr⌉₊
    have hn : n ≤ ⌈1/s.arcErr⌉₊ := Nat.ceil_mono
      (div_le_div_of_nonneg_right ((le_div_iff₀ s.P_pos).mp hx) s.arcErr_pos.le)
    have hy : y ≤ (n:ℝ) * s.arcErr / s.P :=
      hxy _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩)
        ((le_div_iff₀ s.P_pos).mpr ((div_le_iff₀ s.arcErr_pos).mp (Nat.le_ceil _)))
    exact min_le_min_left (1:ℝ) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Nat.ceil_le.mpr ((div_le_iff₀ s.arcErr_pos).mpr ((le_div_iff₀ s.P_pos).mp hy))))
        s.arcErr_pos.le)
  · refine le_trans ?_ (s.dawnRatio_mono (not_le.mp hx).le)
    rw [dawnRatio_one]
    exact (s.dawnRatio y).property.2

lemma dawnRatio_advance (x : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (s.dawnRatio (x + (δ-s.arcErr)/s.P)).val ≤ (s.dawnRatio x).val + δ := by
  set y := x + (δ-s.arcErr)/s.P
  rcases le_total y 0 with hy|hy
  · have hd := s.dawnRatio_mono hy
    rw [dawnRatio_zero] at hd
    exact (show (s.dawnRatio y).val ≤ (0:ℝ) from hd).trans
      (add_nonneg (s.dawnRatio x).property.1 hδ)
  rcases le_total (⌈x * s.P / s.arcErr⌉₊ * s.arcErr) 1 with hx|hx
  · have hceil : (⌈y * s.P / s.arcErr⌉₊:ℝ) * s.arcErr ≤ y*s.P + s.arcErr := by
      rw [← le_div_iff₀ s.arcErr_pos, add_div, div_self s.arcErr_pos.ne']
      exact (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hy s.P_pos.le) s.arcErr_pos.le)).le
    rw [show (s.dawnRatio x).val = _ from min_eq_right hx]
    refine ((min_le_right _ _).trans hceil).trans ?_
    dsimp [y]
    rw [add_mul,div_mul_cancel₀ _ s.P_pos.ne']
    linarith only [(div_le_iff₀ s.arcErr_pos).mp (Nat.le_ceil (x * s.P / s.arcErr))]
  · rw [show (s.dawnRatio x).val = _ from min_eq_left hx]
    exact (s.dawnRatio y).property.2.trans (le_add_of_nonneg_right hδ)

/-- Simple score made out of the cuts at age ratios. -/
def dialAge {L : Type*} [Lattice L] [BoundedOrder L]
    (f : unitInterval → L) (ha : Antitone f) (hz : f 0 = ⊤) (ho : f 1 = ⊥) :
    SimpleScore L where
  level x := f (s.dawnRatio x)
  antitone _ _ he := ha (s.dawnRatio_mono he)
  exhaustive := ⟨0, by rw [dawnRatio_zero,hz]⟩
  separates := ⟨1/s.P, by rw [dawnRatio_one,ho]⟩
  exists_fit := by
    obtain ⟨S,hS⟩ := s.dawnRatio_fit
    exact ⟨S, fun _ _ he h => congrArg f (hS he h)⟩

end Stage

namespace Cubby

variable {s : Stage k} {K₀ K : Level} {h : K₀ ≤ K}
variable (c : Cubby s h) {A : Arith} (T : Tape A) [T.Base] (σ : Branch h)

def dawn := s.dialAge (c.age T) (c.anti_age T) (c.age_zero T) (c.age_one T)

def dawnB := s.dialAge (c.ageB T σ) (c.anti_ageB T σ) (c.ageB_zero T σ) (c.ageB_one T σ)

lemma level_dawn (x) : (c.dawn T).level x = c.age T (s.dawnRatio x) := rfl

lemma level_dawnB (x) : (c.dawnB T σ).level x = c.ageB T σ (s.dawnRatio x) := rfl

lemma rational_dawn : (c.dawn T).Rational := fun _ => c.rational_age T _

lemma rational_dawnB : (c.dawnB T σ).Rational := fun _ => c.rational_ageB T σ _

lemma dawn_nonneg : 0 ≤ c.dawn T :=
  ((c.dawn T).const_le_iff (a := 0)).mpr (by rw [level_dawn,s.dawnRatio_zero,age_zero])

lemma dawnB_nonneg : 0 ≤ c.dawnB T σ :=
  ((c.dawnB T σ).const_le_iff (a := 0)).mpr (by rw [level_dawnB,s.dawnRatio_zero,ageB_zero])

lemma dawn_le : c.dawn T ≤ SimpleScore.const (1/s.P) := by
  rw [SimpleScore.le_const_iff]
  apply le_bot_iff.mp
  exact ((c.dawn T).strict_le_level _).trans (by rw [level_dawn,s.dawnRatio_one,age_one])

lemma dawnB_le : c.dawnB T σ ≤ SimpleScore.const (1/s.P) := by
  rw [SimpleScore.le_const_iff]
  apply le_bot_iff.mp
  exact ((c.dawnB T σ).strict_le_level _).trans (by rw [level_dawnB,s.dawnRatio_one,ageB_one])

lemma diag_dawn : (c.dawn T).pushCut (c.diag T) = (c.part T).flags (c.dawnB T) :=
  SimpleScore.ext (fun _ => c.diag_age T _)

end Cubby
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
