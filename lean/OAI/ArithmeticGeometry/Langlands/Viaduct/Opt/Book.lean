module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Kernel
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Pressurizing a book of offers
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Opt

open Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {Ω : Type}

/-- All offers have nonpositive integral. -/
def Fair [MeasurableSpace Ω] (A : Set (Ω → ℝ)) (ν : Measure Ω) : Prop :=
  ∀ p ∈ A, ∫ ω, p ω ∂ν ≤ 0

structure Book [TopologicalSpace Ω] (A : Set (Ω → ℝ)) : Prop where
  zero : 0 ∈ A
  add {p q} : p ∈ A → q ∈ A → p + q ∈ A
  smul {p} {r : ℝ} : p ∈ A → 0 ≤ r → r • p ∈ A
  cont {p} : p ∈ A → Continuous p

variable [MeasurableSpace Ω]

def waste (A : Set (Ω → ℝ)) (m : Measure Ω) : Set (H m) :=
  {x | ∃ p ∈ A, x ≤ᵐ[m] p}

abbrev bookCone (A : Set (Ω → ℝ)) (m : Measure Ω) := closure (waste A m)

def Polar (A : Set (Ω → ℝ)) {m : Measure Ω} (x : H m) : Prop :=
  ∀ y ∈ bookCone A m, ⟪x, y⟫ ≤ 0

variable [TopologicalSpace Ω] {A B : Set (Ω → ℝ)} {m : Measure Ω}

namespace Book
variable (a : Book A)
include a

lemma nonpos {x : H m} (hx : x ≤ 0) : x ∈ bookCone A m :=

  subset_closure ⟨_, a.zero, ((Lp.coeFn_le ..).mpr hx).trans_eq (Lp.coeFn_zero ..)⟩

private lemma scale {x : H m} {r : ℝ} (hx : x ∈ waste A m) (hr : 0 ≤ r) :
    r • x ∈ waste A m := by
  obtain ⟨p,hp,hx⟩ := hx
  exact ⟨_, a.smul hp hr, (Lp.coeFn_smul r x).trans_le
    (hx.mono fun _ h => mul_le_mul_of_nonneg_left h hr)⟩

lemma convex : Convex ℝ (bookCone A m) := by
  apply Convex.closure
  intro x hx y hy r s hr hs _
  obtain ⟨p,hp,k⟩ := a.scale hx hr
  obtain ⟨q,hq,l⟩ := a.scale hy hs
  refine ⟨_, a.add hp hq, (Lp.coeFn_add ..).trans_le ?_⟩
  exact (k.and l).mono fun _ h => add_le_add h.1 h.2

lemma project (w : H m) :
    ∃ f ∈ bookCone A m, Polar A (w - f) ∧ ⟪w - f, f⟫ = 0 := by
  have z : (0 : H m) ∈ bookCone A m := a.nonpos le_rfl
  obtain ⟨f,hf,e⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨_, z⟩ isClosed_closure.isComplete a.convex w
  have opt := (norm_eq_iInf_iff_real_inner_le_zero a.convex hf).mp e

  have ff : f + f ∈ bookCone A m := by
    refine closure_minimal (t := (fun x : H m => x+x) ⁻¹' bookCone A m) ?_
      (isClosed_closure.preimage (continuous_id'.add continuous_id')) hf
    exact fun x hx => subset_closure (by
      simpa [two_smul] using a.scale hx (show (0:ℝ) ≤ 2 by norm_num))
  have k : ⟪w - f, f⟫ = 0 :=
    le_antisymm (by simpa using opt _ ff) (by simpa using opt _ z)
  exact ⟨f, hf, fun y hy => by simpa [inner_sub_right, k] using opt _ hy, k⟩

lemma bipolar (f : H m) (hf : ∀ x, Polar A x → ⟪x, f⟫ ≤ 0) :
    f ∈ bookCone A m := by
  obtain ⟨g,hg,k,e⟩ := a.project f
  have h : ⟪f-g, f-g⟫ ≤ 0 := by
    rw [inner_sub_right, e, sub_zero]
    exact hf _ k
  have eq : f = g := sub_eq_zero.mp (not_ne_iff.mp (mt real_inner_self_pos.mpr (not_lt.mpr h)))
  rwa [eq]

lemma nn {x : H m} (h : Polar A x) : 0 ≤ x := by
  by_contra hn
  obtain ⟨p,hp,k⟩ := witness (x := -x) (by simpa using hn)
  apply (h _ (a.nonpos (neg_nonpos.mpr hp))).not_gt
  rwa [inner_neg_right, real_inner_comm, ← inner_neg_right]

variable [CompactSpace Ω] [OpensMeasurableSpace Ω] [IsFiniteMeasure m]

lemma l2 {p} (hp : p ∈ A) : MemLp p 2 m :=
  (a.cont hp).memLp_of_hasCompactSupport (.of_compactSpace _)

lemma include_offer {p} (hp : p ∈ A) : ∃ x ∈ bookCone A m, x =ᵐ[m] p :=
  let h := (a.l2 (m := m) hp).coeFn_toLp
  ⟨_, subset_closure ⟨_, hp, h.le⟩, h⟩

lemma fair_iff {x : H m} {ν : Measure Ω} {r} (k : Meter x ν r) :
    Fair A ν ↔ Polar A x := by
  have := k.prob
  constructor
  · intro h
    refine closure_minimal (t := {y | ⟪x, y⟫ ≤ 0}) ?_
      (isClosed_le (continuous_const.inner continuous_id') continuous_const)
    rintro y ⟨p,hp,hyp⟩
    have g := (integral_mono_ae (k.int y)
      ((a.l2 hp).integrable (by norm_num)) (k.ac.ae_le hyp)).trans (h p hp)
    rw [k.reads] at g
    exact nonpos_of_mul_nonpos_right g k.pos
  · intro h p hp
    obtain ⟨y,hy,e⟩ := a.include_offer (m := m) hp
    rw [integral_congr_ae (show p =ᵐ[ν] y from k.ac.ae_le e.symm), k.reads]
    exact mul_nonpos_of_nonneg_of_nonpos k.pos.le (h y hy)


/-- The closed cone is determined by its fair probability laws. -/
lemma subset (b : Book B)
    (h : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν], Fair B ν → Fair A ν) :
    bookCone A m ⊆ bookCone B m := by
  intro f hf
  apply b.bipolar
  intro x hx
  by_cases hz : x = 0
  · simp [hz]
  obtain ⟨ν,r,k⟩ := meter (b.nn hx) hz
  have := k.prob
  exact (a.fair_iff k).mp (h ν ((b.fair_iff k).mpr hx)) f hf

end Book
end OAI.ArithmeticGeometry.Langlands.Viaduct.Opt
