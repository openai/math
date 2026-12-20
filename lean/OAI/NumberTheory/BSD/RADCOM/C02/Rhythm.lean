module
public import OAI.NumberTheory.BSD.RADCOM.C02.Listen
public import OAI.NumberTheory.RankCircuits.Mean

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

open Filter
open scoped Topology

variable {P : Type}

/-- Scale/sampling rhythm. -/
structure Rhythm (ν : P → ℝ) where
  wt_pos : ∀ v, 0 < ν v
  rate : ℕ → ℝ
  pos : ∀ i, 0 < rate i
  fast : Tendsto (fun i => rate (i+1) / rate i) atTop (𝓝 0)
  Sample : ℕ → P → Type 1
  mean (i v) : OAI.NumberTheory.RankCircuits.Mean (Sample i v)

namespace Rhythm

variable {ν : P → ℝ} (R : Rhythm ν)

/-- Packed sample. -/
structure Beat where
  i : ℕ
  v : P
  j : R.Sample i v

variable [Fintype P]

/-- Total weight. -/
def mass (_ : Rhythm ν) : ℝ := ∑ v, ν v

lemma mass_pos [Nonempty P] : 0 < R.mass :=
  Finset.sum_pos (fun v _ => R.wt_pos v) Finset.univ_nonempty

/-- Expectation at a scale, including place weights. -/
def avg (i : ℕ) (f : R.Beat → ℝ) : ℝ :=
  (∑ v, ν v * (R.mean i v).avg (fun j => f ⟨i,v,j⟩)) / R.mass

lemma avg_add (i : ℕ) (f g : R.Beat → ℝ) :
    R.avg i (fun a => f a + g a) = R.avg i f + R.avg i g := by
  simp [avg, mul_add, Finset.sum_add_distrib, add_div]

lemma avg_const_mul (i : ℕ) (c : ℝ) (f : R.Beat → ℝ) :
    R.avg i (fun a => c * f a) = c * R.avg i f := by
  unfold avg
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [OAI.NumberTheory.RankCircuits.Mean.const_mul, mul_left_comm]

/-- Previous expectation minus next evaluation. -/
def diff (i : ℕ) (v : P) (j : R.Sample (i+1) v) :
    (R.Beat → ℝ) →ₗ[ℝ] ℝ where
  toFun f := R.avg i f - f ⟨i+1,v,j⟩
  map_add' f g := by
    nth_rw 1 [show f + g = fun a => f a + g a from rfl]
    rw [R.avg_add, Pi.add_apply]; ring
  map_smul' c f := by
    change R.avg i (fun a => c * f a) - c * _ = c * _
    rw [R.avg_const_mul, mul_sub]

variable {F : Frame} [Copies F] {S : Signals F}

def Transfers (r : R.Beat → Room S) : Prop :=
  ∀ i v j, Compares r (R.diff i v j) (R.rate i / R.mass)

variable [Nonempty P]

lemma avg_const (i : ℕ) (c : ℝ) : R.avg i (fun _ => c) = c := by
  simp only [avg, OAI.NumberTheory.RankCircuits.Mean.const, ← Finset.sum_mul]
  change R.mass * c / R.mass = c
  field_simp [R.mass_pos.ne']

lemma diff_const (i v j) (c : ℝ) : R.diff i v j (fun _ => c) = 0 := by
  change R.avg i _ - c = 0
  rw [R.avg_const, sub_self]

lemma avg_mono (i : ℕ) {f g : R.Beat → ℝ}
    (hf : OAI.NumberTheory.RankCircuits.Mean.Bounded f) (hg : OAI.NumberTheory.RankCircuits.Mean.Bounded g)
    (h : ∀ a : R.Beat, a.i = i → f a ≤ g a) :
    R.avg i f ≤ R.avg i g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left
      ((R.mean i v).mono (hf.comp _) (hg.comp _) (fun j => h ⟨i,v,j⟩ rfl))
      (R.wt_pos v).le)
    R.mass_pos.le

def globalMean (i : ℕ) : OAI.NumberTheory.RankCircuits.Mean R.Beat where
  avg := R.avg i
  const := R.avg_const i
  add := R.avg_add i
  const_mul := R.avg_const_mul i
  mono hf hg h := R.avg_mono i hf hg (fun a _ => h a)

lemma diff_bound (i v j) {f : R.Beat → ℝ} {B : ℝ} (hf : ∀ a, |f a| ≤ B) :
    |R.diff i v j f| ≤ 2 * B := by
  refine (abs_sub _ _).trans ?_
  rw [two_mul]
  refine add_le_add (abs_le.mpr ⟨?_, ?_⟩) (hf _)
  · exact (R.globalMean i).ge_const ⟨B,hf⟩ (fun a => (abs_le.mp (hf a)).1)
  · exact (R.globalMean i).le_const ⟨B,hf⟩ (fun a => (abs_le.mp (hf a)).2)

end Rhythm
end OAI.NumberTheory.BSD.RADCOM.C02
