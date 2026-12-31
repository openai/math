module

public import OAI.NumberTheory.Langlands.Explicit.RecurrenceAPI

/-!
# Atomic tail estimates
-/

@[expose] public section
noncomputable section

open Complex Filter Set
open scoped Topology

namespace OAI.NumberTheory.Langlands.Explicit

/-- Pairing of a point-mass distribution. -/
def atomic (α f : ℝ → ℂ) : ℂ := ∑' x, α x * f x

/-- Total atomic mass (when summable on `s`). -/
def atomicMass (α : ℝ → ℂ) (s : Set ℝ) : ℝ := ∑' x, ‖s.indicator α x‖

def AtomicLocal (α : ℝ → ℂ) : Prop :=
  ∀ {K : Set ℝ}, IsCompact K → K ⊆ Ioi 0 → Summable (K.indicator α)

/-- Mass of translates is eventually small on sufficiently short windows. -/
def AtomicSmall (α : ℝ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
    ∀ᶠ y in atTop, atomicMass α (Metric.closedBall y r) < ε

variable {α f g : ℝ → ℂ} {s : Set ℝ} {C : ℝ}

lemma norm_atomic_term (hs : Function.support f ⊆ s) (hb : ∀ x, ‖f x‖ ≤ C) (x : ℝ) :
    ‖α x * f x‖ ≤ ‖s.indicator α x‖ * C := by
  by_cases h : x ∈ s
  · rw [indicator_of_mem h, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  · simp [h, show f x = 0 from not_ne_iff.mp (mt (@hs x) h)]

lemma summable_atomic (h : Summable (s.indicator α))
    (hs : Function.support f ⊆ s) (hb : ∀ x, ‖f x‖ ≤ C) :
    Summable (fun x ↦ α x * f x) :=
  (h.norm.mul_right C).of_norm_bounded (norm_atomic_term hs hb)

lemma norm_atomic (h : Summable (s.indicator α))
    (hs : Function.support f ⊆ s) (hb : ∀ x, ‖f x‖ ≤ C) :
    ‖atomic α f‖ ≤ atomicMass α s * C := by
  rw [atomicMass, ← tsum_mul_right]
  exact tsum_of_norm_bounded (h.norm.mul_right C).hasSum (norm_atomic_term hs hb)

lemma atomic_sub (hf : Summable (fun x ↦ α x * f x))
    (hg : Summable (fun x ↦ α x * g x)) :
    atomic α f - atomic α g = atomic α (fun x ↦ f x - g x) := by
  simp only [atomic,mul_sub,hf.tsum_sub hg]

lemma AtomicLocal.closedBall (h : AtomicLocal α) (r : ℝ) :
    ∀ᶠ y in atTop, Summable ((Metric.closedBall y r).indicator α) := by
  filter_upwards [eventually_gt_atTop r] with y hy
  refine h (isCompact_closedBall ..) (fun x hx ↦ ?_)
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hx
  exact mem_Ioi.mpr (by linarith)

lemma AtomicSmall.diffuseLimits (h : AtomicSmall α) (hl : AtomicLocal α) : DiffuseLimits α := by
  intro y hy L hL x f hd hb hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,he⟩ := h (ε/2) (half_pos hε)
  filter_upwards [hs r hr] with n hn
  rw [dist_zero_right]
  have hc : HasCompactSupport (f n) := (isCompact_closedBall x r).of_isClosed_subset
    (isClosed_tsupport _) (hn.trans Metric.ball_subset_closedBall)
  refine lt_of_le_of_lt (le_of_tendsto (hL _ (hd n) hc).norm ?_) (half_lt_self hε)
  filter_upwards [(tendsto_atTop_add_const_left _ x hy).eventually ((hl.closedBall r).and he)]
    with m hm
  refine (norm_atomic (f := fun t ↦ f n (t-y m)) hm.1 ?_ (fun _ ↦ hb n _)).trans (by simpa using hm.2.le)
  intro t ht
  have := hn (subset_tsupport (f n) (show t - y m ∈ Function.support (f n) from ht))
  rw [Metric.mem_ball, ← dist_add_right _ _ (y m), sub_add_cancel] at this
  exact Metric.mem_closedBall.mpr this.le

lemma atomicMass_cover {s t u : Set ℝ} (h : s ⊆ t ∪ u)
    (ht : Summable (t.indicator α)) (hu : Summable (u.indicator α)) :
    atomicMass α s ≤ atomicMass α t + atomicMass α u := by
  have hb (x : ℝ) : ‖s.indicator α x‖ ≤ ‖t.indicator α x‖ + ‖u.indicator α x‖ := by
    by_cases hx : x ∈ s
    · rcases h hx with he | he <;> simp [hx,he]
    · simpa [hx] using add_nonneg (norm_nonneg (t.indicator α x)) (norm_nonneg (u.indicator α x))
  have hi := ht.norm.add hu.norm
  rw [atomicMass,atomicMass,atomicMass, ← ht.norm.tsum_add hu.norm]
  exact (hi.of_norm_bounded hb).norm.tsum_le_tsum hb hi

lemma AtomicSmall.tail (h : AtomicSmall α) (hl : AtomicLocal α) (R : ℝ) :
    ∃ C, ∀ᶠ y in atTop, atomicMass α (Metric.closedBall y R) ≤ C := by
  obtain ⟨r,hr,he⟩ := h 1 zero_lt_one
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (R/r) (by norm_num : (1:ℝ) < 2)
  have aux (n : ℕ) : ∃ C, ∀ᶠ y in atTop, ∀ s ⊆ Metric.closedBall y (2^n*r),
      atomicMass α s ≤ C := by
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      refine ⟨1+1, ?_⟩
      filter_upwards [he, hl.closedBall r] with y hy hi s hs
      exact (atomicMass_cover (hs.trans subset_union_left) hi hi).trans (add_le_add hy.le hy.le)
    | succ n ih =>
      obtain ⟨C,hC⟩ := ih
      rw [pow_succ',mul_assoc]
      let a := 2^n*r
      have H := hC.and (hl.closedBall a)
      refine ⟨C+C,?_⟩
      filter_upwards [(tendsto_atTop_add_const_right _ (-a) tendsto_id).eventually H,
        (tendsto_atTop_add_const_right _ a tendsto_id).eventually H] with y hn hp s hs
      refine (atomicMass_cover ?_ hn.2 hp.2).trans (add_le_add (hn.1 _ Subset.rfl)
        (hp.1 _ Subset.rfl))
      refine hs.trans ?_
      intro x hx
      change x ∈ Metric.closedBall y (2*a) at hx
      simp only [mem_union,Metric.mem_closedBall,Real.dist_eq,abs_le,id_eq] at hx ⊢
      rcases le_total x y with h | h
      · left; constructor <;> linarith
      · right; constructor <;> linarith
  obtain ⟨C,hC⟩ := aux n
  exact ⟨C,hC.mono fun y hy ↦ hy _ (Metric.closedBall_subset_closedBall
    ((div_lt_iff₀ hr).mp hn).le)⟩

end OAI.NumberTheory.Langlands.Explicit
