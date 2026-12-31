module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Mint
public import OAI.NumberTheory.Langlands.BlochKato.SR.Meter
import OAI.NumberTheory.Langlands.BlochKato.SR.Pool.PoolLaws
import OAI.Analysis.Langlands.Age.Profile
import OAI.Analysis.Langlands.Age.Score.Kernel

/-!
# Payments on a profile

Paying at f (billing with weight f) defines a meter on the filter
of almost all phases with positive f. This allows monotonicity,
Cauchy–Schwarz etc. on bounded variables.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open _root_.MeasureTheory Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {Ω : Type} [MeasurableSpace Ω]
  {M : Age.Score G} {μ : Measure Ω} {lab : Ω → TimeGroup G}
  {B : Mint M μ lab} {f g : Age G}

namespace Paper

theorem point (hf : Paper M f) (z) : 0 ≤ f z := hf.nonneg z

theorem zero : Paper M 0 :=
  ⟨le_rfl, .zero, continuous_const, .zero⟩

theorem add (hf : Paper M f) (hg : Paper M g) : Paper M (f+g) :=
  ⟨add_nonneg hf.nonneg hg.nonneg, hf.compact.add hg.compact,
    hf.continuous.add hg.continuous, hf.test.add hg.test⟩

theorem smul (hf : Paper M f) {c : ℝ} (hc : 0 ≤ c) : Paper M (c • f) :=
  ⟨fun z => mul_nonneg hc (hf.nonneg z), hf.compact.smul _,
    continuous_const.mul hf.continuous, hf.test.smul _⟩

theorem sum {ι : Type*} {f : ι → Age G} {s : Finset ι} (h : ∀ i ∈ s, Paper M (f i)) :
    Paper M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem guard {α : Type*} {l : Filter α} {lab : α → TimeGroup G}
    (hf : Paper M f) (pos : ∀ᶠ i in l, 0 < f (lab i)) {t : TimeGroup G → ℝ}
    (ht : Continuous t) :
    Guarded l (fun i => t (lab i)) := by
  obtain ⟨C,h⟩ := hf.compact.hasCompactSupport.exists_bound_of_continuousOn ht.continuousOn
  exact ⟨C, pos.mono fun _ hi => h _ (subset_tsupport _ hi.ne')⟩

theorem integrable_mul (hf : Paper M f) {t : TimeGroup G → ℝ} (ht : Continuous t) :
    Integrable (fun z => f z * t z) (TimeGroup.kappa G) :=
  (hf.continuous.mul ht).integrable_of_hasCompactSupport
    hf.compact.hasCompactSupport.mul_right

end Paper

/-! A tactic to gather terms into one linear total. -/

namespace Gather

variable {α : Type*} (T : (α → ℝ) →ₗ[ℝ] ℝ) (X Y : α → ℝ) (a : ℝ)

theorem add : T X + T Y = T (fun i => X i + Y i) := (map_add ..).symm
theorem neg : -T X = T (fun i => -X i) := (map_neg ..).symm
theorem sub : T X - T Y = T (fun i => X i - Y i) := (map_sub ..).symm
theorem mul : a * T X = T (fun i => a * X i) := (map_smul T a X).symm

theorem mul' : T X * a = T (fun i => X i * a) := by
  simpa only [mul_comm a] using mul T X a

theorem div : T X / a = T (fun i => X i / a) := by
  simp only [div_eq_mul_inv, mul']

end Gather

/-- Simplify the target by gathering additive linear functionals
and pulling scalars inside. -/
scoped macro "gather_meter" : tactic =>
  `(tactic| simp only [Gather.add, Gather.sub, Gather.neg, Gather.mul, Gather.mul', Gather.div])

namespace Mint

variable (B f)

theorem pay_def (X) :
    B.pay f X = B.bill.toLinearMap (fun i => f (lab i) * X i) := rfl

theorem pay_congr {X Y} (h : ∀ i, f (lab i) ≠ 0 → X i = Y i) :
    B.pay f X = B.pay f Y := by
  rw [pay_def, pay_def]
  congr 1
  funext i
  by_cases p : f (lab i) = 0
  · rw [p, zero_mul, zero_mul]
  · rw [h i p]

theorem pay_add (g : Age G) (X) :
    B.pay (f+g) X = B.pay f X + B.pay g X := by
  simp only [pay_def, Age.add_apply, add_mul]
  gather_meter

theorem pay_smul (c : ℝ) (X) : B.pay (c • f) X = c * B.pay f X := by
  simp only [pay_def, Age.smul_apply, mul_assoc]
  gather_meter

/-- Almost everywhere with f positive. -/
def here (_B : Mint M μ lab) (f : Age G) : Filter Ω :=
  ae μ ⊓ principal {ω | 0 < f (lab ω)}

theorem pos : ∀ᶠ i in B.here f, 0 < f (lab i) :=
  (eventually_mem_set.mpr (mem_inf_of_right (mem_principal_self _)))

theorem here_iff {p : Ω → Prop} :
    (∀ᶠ i in B.here f, p i) ↔ ∀ᵐ i ∂μ, 0 < f (lab i) → p i :=
  mem_inf_principal

variable {B f}

namespace Keeps

variable (k : B.Keeps)
include k

theorem pay_nonneg (hf : Paper M f) {X} (g : Guarded (B.here f) X)
    (h : ∀ᶠ i in B.here f, 0 ≤ X i) : 0 ≤ B.pay f X := by
  obtain ⟨C, g⟩ := g
  apply B.bill.nonneg
  · refine ⟨_, (k.proj.integrable_comp_of_integrable f.integrable).mul_const C, ?_⟩
    filter_upwards [(B.here_iff f).mp g] with i hi
    change |f (lab i) * X i| ≤ f (lab i) * C
    rcases (hf.point (lab i)).eq_or_lt with p|p
    · simp [← p]
    · rw [abs_mul, abs_of_pos p]
      exact mul_le_mul_of_nonneg_left (hi p) p.le
  · filter_upwards [(B.here_iff f).mp h] with i hi
    change 0 ≤ f (lab i) * X i
    rcases (hf.point (lab i)).eq_or_lt with p|p
    · simp [← p]
    · exact mul_nonneg p.le (hi p)

/-- Payment viewed as a meter. -/
def meter (hf : Paper M f) : BillMeter (B.here f) where
  e := B.pay f
  nonneg := k.pay_nonneg hf

theorem pay_integral {t : TimeGroup G → ℝ}
    (ht : Integrable (fun z => f z * t z) (TimeGroup.kappa G)) :
    B.pay f (fun i => t (lab i)) = ∫ z, f z * t z ∂TimeGroup.kappa G :=
  (B.bill.integral (k.proj.integrable_comp_of_integrable ht)).trans
    (Age.int_mp k.proj ht.aestronglyMeasurable)

theorem pay_one (f) : B.pay f (fun _ => 1) = Age.H f := by
  simpa only [mul_one, Age.H_def] using
    k.pay_integral (f:=f) (t:=fun _ => 1) (f.integrable.mul_const 1)

theorem pay_u (f) :
    B.pay f (fun i => Age.u (lab i)) = Age.V f := by
  rw [k.pay_integral, Age.V_def]
  · simp only [mul_comm]
  · simpa only [mul_comm] using f.integrable_u

theorem pay_affine (f) (a b : ℝ) :
    B.pay f (fun i => a + b * Age.u (lab i)) = a * Age.H f + b * Age.V f := by
  rw [← k.pay_one, ← k.pay_u]
  gather_meter
  simp only [mul_one]

theorem solar_backed (hf : Paper M f) (x) : B.Backed f (B.solar f x) :=
  ⟨_, fun i => ((k.pool i).speed (hf.point _) x).trans_le (mul_comm ..).le⟩

end Keeps

variable {m n : B.Edit}

theorem Backed.off (hm : B.Backed f m) (i) (h : f (lab i) = 0) : m i = 0 := by
  obtain ⟨C,H⟩ := hm
  specialize H i
  rw [h, mul_zero] at H
  exact dist_eq_zero.mp (le_antisymm H dist_nonneg)

theorem Backed.norm (hm : B.Backed f m) :
    Guarded (B.here f) (fun i => dist (m i) 0 / f (lab i)) := by
  obtain ⟨C,H⟩ := hm
  refine ⟨C, (B.pos f).mono fun i h => ?_⟩
  rw [abs_of_nonneg (div_nonneg dist_nonneg h.le)]
  exact (div_le_iff₀ h).mpr (H i)

namespace Keeps

variable (k : B.Keeps)
include k

theorem guard_J (hm : B.Backed f m) (x) :
    Guarded (B.here f) (fun i => (B.P i).J (m i) x / f (lab i)) := by
  refine (hm.norm.mul (Guarded.const (dist x 0))).mono' ?_
  filter_upwards [B.pos f] with i hi
  have p := k.pool i
  have a := p.mixed (m i) 0 x 0
  have b := p.mixed (m i) 0 0 x
  rw [dist_comm 0 x] at b
  simp only [p.zero_left, p.zero_right, sub_zero, zero_sub] at a b
  rw [abs_div, abs_of_pos hi, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (abs_le'.mpr ⟨a,b⟩) hi.le

theorem guard_γ (hm : B.Backed f m) (x) : Guarded (B.here f) (B.γ f m x) := by
  have h := hm.norm.sq.div_const 2
  simp only [div_pow, div_right_comm _ _ (2:ℝ)] at h
  exact (h.add (.const _)).sub (k.guard_J hm x)

theorem guard_η (hm : B.Backed f m) (x) : Guarded (B.here f) (B.η f m x) := by
  apply Guarded.of_sq
  refine ((k.guard_γ hm x).const_mul 2).mono' ?_
  filter_upwards [B.pos f] with i hi
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mp ((k.pool i).lower hi _ _)

theorem guard_defect (hm : B.Backed f m) (hn : B.Backed f n) :
    Guarded (B.here f) (fun i => (B.P i).defect (f (lab i)) (m i) (n i)) := by
  refine (((k.guard_γ hm 0).add (k.guard_γ hn 0)).div_const 2).mono' ?_
  filter_upwards [B.pos f] with i hi
  rw [abs_of_nonneg ((B.P i).defect_nonneg ..)]
  exact (le_add_of_nonneg_left ((k.pool i).Γ_nonneg hi ..)).trans
    ((k.pool i).mid_Γ' hi (m i) (n i) 0)

end Keeps
end Mint
end OAI.NumberTheory.Langlands.BlochKato.SR
