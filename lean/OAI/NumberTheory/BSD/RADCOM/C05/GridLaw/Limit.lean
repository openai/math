module

public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Law
import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Construct
import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.API
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic

/-!
# Limiting moment laws on clouds of ultrafilters
-/

noncomputable section
open Filter MeasureTheory OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss Topology Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM.C05.GridLaw

variable {l : Ultrafilter ℕ} {D : ℕ → Deck}

def FinMom (l : Ultrafilter ℕ) (f : View D) :=
  ∀ j : ℕ, ∃ B, ∀ᶠ i in (l : Filter ℕ), (D i).avg (fun a ↦ |f i a| ^ j) ≤ B

namespace FinMom

variable {f g : View D}

theorem add (hf : FinMom l f) (hg : FinMom l g) : FinMom l (fun i a ↦ f i a + g i a) := by
  intro j
  obtain ⟨B,h⟩ := hf j
  obtain ⟨C,h'⟩ := hg j
  use 2 ^ j * (B + C)
  filter_upwards [h,h'] with i h h'
  exact ((D i).avg_add_pow_le _ _ j).trans
    (mul_le_mul_of_nonneg_left (add_le_add h h') (by positivity))

theorem mono (hg : FinMom l g) (h : ∀ i a, |f i a| ≤ |g i a|) : FinMom l f := fun j ↦
  (hg j).imp fun _ hj ↦ hj.mono fun i hi ↦ le_trans
    ((D i).avg_le fun a ↦ pow_le_pow_left₀ (abs_nonneg _) (h i a) j) hi

theorem const (c : ℝ) : FinMom l (D := D) (fun _ _ ↦ c) :=
  fun _ ↦ ⟨_, Eventually.of_forall fun i ↦ ((D i).avg_const _).le⟩

theorem sum (s : Finset ℕ) {f : ℕ → View D} (h : ∀ k, FinMom l (f k)) :
    FinMom l (fun i a ↦ ∑ k ∈ s, f k i a) := by
  induction s using Finset.induction with
  | empty => simpa using const 0
  | @insert k s hk ih => simpa [hk] using (h k).add ih

end FinMom

variable {k : Kinds} {p : Pairs} {n : ℕ} {M : ℕ → ℝ} {g : (i : ℕ) → (D i).α → HMat ℕ}

theorem Bounds.norm (h : Bounds k p n M l D g) : FinMom l (fun i a ↦ 1 + ‖g i a‖) := by
  have ent r s : FinMom l (fun i a ↦ ‖g i a r s‖ ^ 2) := by
    intro j
    use M (2*j)
    simpa [pow_mul] using h.moment (2*j) r s
  let s := p.axes n
  apply ((FinMom.const 2).add (FinMom.sum s fun r ↦ FinMom.sum s (ent r))).mono
  intro i a
  have hon := (h.valid i a).on
  rw [← QMat.norm_sq_eq_sum hon.1 hon.2, HMat.norm_mat, abs_of_nonneg (by positivity)]
  exact le_trans (by nlinarith) (le_abs_self _)

def space (k : Kinds) (s : Finset ℕ) : Submodule ℝ (HMat ℕ) where
  carrier := {A | k.Valid s true A}
  add_mem' := Kinds.Valid.add
  zero_mem' := Kinds.Valid.zero
  smul_mem' c _ h := Kinds.Valid.real_smul h c

local instance (s : Finset ℕ) : FiniteDimensional ℝ (space k s) :=
  have hh : space k s ≤ HMat.supported s := fun _ h ↦ Kinds.Valid.on h
  FiniteDimensional.of_injective (Submodule.inclusion hh) (Submodule.inclusion_injective hh)

theorem Lift.measurable {C : Cloud l D} (s : Finset ℕ) (g' : C.Ω → space k s)
    (h : Lift C g (fun x ↦ g' x)) : StronglyMeasurable (fun x ↦ (g' x : HMat ℕ)) := by
  borelize (HMat ℕ)
  rw [stronglyMeasurable_iff_measurable_separable]
  constructor
  · refine measurable_of_isClosed fun S hs ↦ ?_
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp
    have hf := Metric.lipschitz_infDist_pt S
    have m := ((h.good_comp (Pleasant.of_lipschitz hf)).transfer
      (fun x ↦ (hf.continuous.tendsto _).comp (h.tendsto x))).1
    simp only [preimage, hs.mem_iff_infDist_zero hne]
    exact measurableSet_eq_fun m measurable_const
  · apply (TopologicalSpace.isSeparable_range
      (continuous_subtype_val (p := fun A ↦ A ∈ space k s))).mono
    rintro _ ⟨x,rfl⟩
    exact ⟨g' x,rfl⟩

theorem Bounds.limit (h : Bounds k p n M l D g) :
    ∃ (C : Cloud l D) (g' : C.Ω → HMat ℕ),
      Lift C g g' ∧ IsShift k p n M C.μ g' := by
  obtain ⟨C,hC⟩ := exists_cloud _ h.norm
  let E := space k (p.axes n)
  let : ProperSpace E := FiniteDimensional.proper ℝ _
  let f i : E := ⟨g (C.index i) (C.draw i), h.valid ..⟩
  have hx x : ∃ y, Tendsto f (C.u x) (𝓝 y) := by
    obtain ⟨B,hB⟩ := ((hC 1).tends x).isBoundedUnder_le
    obtain ⟨y,_,hy⟩ := (isCompact_closedBall (0:E) B).ultrafilter_le_nhds' ((C.u x).map f)
      (by
        rw [Ultrafilter.mem_map]
        rw [eventually_map] at hB
        filter_upwards [hB] with i hi
        rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
        rw [pow_one] at hi
        exact le_trans (le_add_of_nonneg_left zero_le_one) hi)
    exact ⟨y,hy⟩
  choose y hy using hx
  have hl : Lift C g (fun x ↦ y x) :=
    ⟨hC, fun x ↦ (continuous_subtype_val.tendsto _).comp (hy x)⟩
  refine ⟨C,_,hl,fun x ↦ (y x).2,⟨Lift.measurable _ y hl, fun j ↦ ?_⟩,fun j r s ↦ ?_⟩
  · simp only [dist_zero_right]
    exact ((hl.good j).transfer (fun x ↦ (tendsto_const_nhds.add (hl.tendsto x).norm).pow j)).2.1
  · exact le_of_tendsto
      (hl.tends_avg (f := fun A ↦ ‖A r s‖ ^ j) (by fun_prop) (by fun_prop))
      (h.moment j r s)

public theorem cloud_service : CloudService where
  exists_cloud {k p n β M l D E g h} inp := by
    obtain ⟨C,g',hg,hL⟩ := inp.lane.limit
    obtain ⟨J,h',hh,hS⟩ := inp.step.limit
    refine ⟨C,J,g',h',hg,hh,hL,hS,fun {m} c x ho ↦ ?_,fun x y hx hy ↦ ?_⟩
    · have hf : Pleasant (fun A : HMat ℕ ↦ ∏ j, A.quad (x j)) := by fun_prop
      rw [← sub_eq_zero]
      exact tendsto_nhds_unique
        ((hh.tends_avg hf (by fun_prop)).sub (hg.tends_avg hf (by fun_prop)))
        (inp.orth c x ho)
    · have hf : Pleasant (fun A : HMat ℕ ↦ A.quad x * A.quad y) := by fun_prop
      exact tendsto_nhds_unique
        ((hh.tends_avg hf (by fun_prop)).sub (hg.tends_avg hf (by fun_prop)))
        (inp.mixed x y hx hy)

end OAI.NumberTheory.BSD.RADCOM.C05.GridLaw
