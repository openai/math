module

public import OAI.NumberTheory.Langlands.Jordan
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Drizzle

/-!
# Row of positive pieces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open LatticeModifications Sweep

open MeasureTheory

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]
 {μ : Measure G} {Ω : Jordan μ}

/-- The contributing parts. -/
def drops (p : Finpartition Ω) : Finset (Jordan μ) :=
  p.parts.filter (fun k => 0 < μ.real k)

lemma mem_drops {p : Finpartition Ω} {k} :
    k ∈ drops p ↔ k ∈ p.parts ∧ 0 < μ.real k :=
  Finset.mem_filter

lemma sum_drops {A : Type*} [AddCommMonoid A] {f : Jordan μ → A}
    (h : Mask.Add f)
    (null : ∀ k : Jordan μ, μ.real k = 0 → f k = 0)
    (p : Finpartition Ω) :
    ∑ k : drops p, f k = f Ω := by
  rw [Finset.sum_coe_sort, ← h.sum_parts p]
  refine Finset.sum_subset (Finset.filter_subset ..) ?_
  intro k mem not
  apply null
  exact le_antisymm (not_lt.mp (fun pos => not (mem_drops.mpr ⟨mem,pos⟩))) measureReal_nonneg

lemma choose_center {k} (h : 0 < μ.real (k : Jordan μ)) : ∃ g, g ∈ k := by
  by_contra! e
  simp [show (k : Set G) = ∅ from Set.eq_empty_iff_forall_notMem.mpr e] at h

variable [IsFiniteMeasureOnCompacts μ]

def row (h : 0 < μ.real Ω) (p : Finpartition Ω) : Rain (Jordan μ) G where
  part := drops p
  mask i := i
  center i := (choose_center (mem_drops.mp i.prop).2).choose
  weight i := μ.real (i : Jordan μ) / μ.real Ω
  nn i := by positivity
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv, sum_drops (Jordan.maskAdd_real _) (fun _ e => e), div_self h.ne']

lemma row_ok (h : 0 < μ.real Ω) (p : Finpartition Ω)
    (i : (row h p).part) :
    (row h p).mask i ∈ p.parts ∧ 0 < μ.real ((row h p).mask i) ∧
      (row h p).mask i ≤ Ω ∧
      (row h p).center i ∈ (row h p).mask i := by
  obtain ⟨k,pos⟩ := mem_drops.mp i.prop
  exact ⟨k,pos,p.le k,(choose_center pos).choose_spec⟩

lemma row_count (h : 0 < μ.real Ω) (p : Finpartition Ω) {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : Jordan μ → A}
    (add : Mask.Add f) (null : ∀ k : Jordan μ, μ.real k = 0 → f k = 0) :
    (row h p).read (fun i => (μ.real ((row h p).mask i))⁻¹ • f ((row h p).mask i)) =
      (μ.real Ω)⁻¹ • f Ω := by
  rw [← sum_drops add null p, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  congr 1
  change μ.real i.val / μ.real Ω * (μ.real i.val)⁻¹ = _
  rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (mem_drops.mp i.prop).2.ne', one_mul]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
