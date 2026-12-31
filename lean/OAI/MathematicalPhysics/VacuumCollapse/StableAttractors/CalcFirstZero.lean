module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalSolve

-- internal

/-!
# First zero with smooth parameters

A small corollary of the implicit function theorem. Using the first zero
rather than a local implicit function makes the output canonical on a region,
with no need for any bounds on the function past the zero.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Filter
open scoped Topology

/-- Position of first zero to the right of `a` (search includes `a`). -/
def firstZero (a : ℝ) (f : ℝ → ℝ) : ℝ := sInf {t | a ≤ t ∧ f t = 0}

/-- Certificate for a first zero, strictly to the right of the search start point. -/
structure FirstZero (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop where
  lt : a < t
  zero : f t = 0
  first : ∀ s ∈ Ico a t, f s ≠ 0

section
variable {a b t : ℝ} {f : ℝ → ℝ}

theorem FirstZero.eq (h : FirstZero a f t) : firstZero a f = t := by
  have : IsLeast {s | a ≤ s ∧ f s = 0} t :=
    ⟨⟨h.lt.le, h.zero⟩, fun _ hs => not_lt.mp fun hst => h.first _ ⟨hs.1, hst⟩ hs.2⟩
  exact this.csInf_eq

theorem exists_firstZero (hc : ContinuousOn f (Icc a b)) (ha : f a ≠ 0)
    (hz : 0 ∈ f '' Icc a b) :
    ∃ t ≤ b, FirstZero a f t := by
  have hc' : IsCompact (Icc a b ∩ f ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ⟨ht, ht0⟩, hmin⟩ := hc'.exists_isLeast hz
  refine ⟨t, ht.2, ht.1.lt_of_ne ?_, ht0, fun s hs hs0 => ?_⟩
  · rintro rfl
    exact ha ht0
  exact not_le.mpr hs.2 (hmin ⟨⟨hs.1, hs.2.le.trans ht.2⟩, hs0⟩)

theorem exists_firstZero_ivt (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (ha : f a < 0) (hb : 0 ≤ f b) :
    ∃ t ≤ b, FirstZero a f t :=
  exists_firstZero hc ha.ne (intermediate_value_Icc hab hc ⟨ha.le, hb⟩)

end

theorem eventually_all_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set Y} (hs : IsCompact s) {x : X} {p : X → Y → Prop}
    (hp : ∀ y ∈ s, ∀ᶠ z in 𝓝 (x, y), p z.1 z.2) :
    ∀ᶠ x' in 𝓝 x, ∀ y ∈ s, p x' y :=
  hs.eventually_forall_of_forall_eventually hp

theorem eventually_all_uIcc {X : Type*} [TopologicalSpace X]
    {x : X} {a b : X → ℝ} {p : X → ℝ → Prop}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hp : ∀ t ∈ uIcc (a x) (b x), ∀ᶠ z in 𝓝 (x, t), p z.1 z.2) :
    ∀ᶠ x' in 𝓝 x, ∀ t ∈ uIcc (a x') (b x'), p x' t := by
  simp only [← segment_eq_uIcc, segment_eq_image, forall_mem_image] at hp ⊢
  apply eventually_all_compact isCompact_Icc
  intro t ht
  have h : ContinuousAt (fun z : X × ℝ => (z.1, (1 - z.2) • a z.1 + z.2 • b z.1)) (x, t) :=
    continuousAt_fst.prodMk
      (((continuousAt_const.sub continuousAt_snd).smul (ha.comp continuousAt_fst)).add
       (continuousAt_snd.smul (hb.comp continuousAt_fst)))
  exact h.eventually (hp ht)

variable {t : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {k : WithTop ℕ∞} {x : X}

variable {a : X → ℝ} {f : X → ℝ → ℝ}
  (h : FirstZero (a x) (f x) t)
  (ha : ContinuousAt a x)
  (hc : ∀ s ∈ Ico (a x) t, ContinuousAt (Function.uncurry f) (x, s))
  (hk : k ≠ 0)
  (hd : ContDiffAt ℝ k (Function.uncurry f) (x, t))
  (hv : fderiv ℝ (Function.uncurry f) (x, t) (0, 1) ≠ 0)
include h ha hc hk hd hv

/-- Stability of a transverse first zero. Only continuity at points of
the search prefix, plus local regularity at the zero, is needed. Also, `firstZero`
picks out the full germ of the zero set by the implicit function theorem. -/
theorem FirstZero.stable_graph :
    (∀ᶠ z in 𝓝 (x, t), f z.1 z.2 = 0 → firstZero (a z.1) (f z.1) = z.2) ∧
    ContDiffAt ℝ k (fun x => firstZero (a x) (f x)) x ∧
    ∀ᶠ x' in 𝓝 x, FirstZero (a x') (f x') (firstZero (a x') (f x')) := /-impl-/ by
  have hi : (fderiv ℝ (Function.uncurry f) (x, t) ∘L .inr ℝ X ℝ).IsInvertible :=
    invertible_real hv
  let g := hd.implicitFunction hk hi
  have gx : g x = t := hd.implicitFunction_apply_self hk hi
  have gd : ContDiffAt ℝ k g x := hd.contDiffAt_implicitFunction hk hi
  have hu_loc : ∀ᶠ z in 𝓝 (x, t), f z.1 z.2 = 0 → g z.1 = z.2 :=
    (hd.eventually_apply_eq_iff_implicitFunction hk hi).mono
      fun _ hz e => hz.mp (e.trans h.zero.symm)
  have hu : ∀ᶠ x' in 𝓝 x, ∀ s ∈ uIcc (a x') (g x'), f x' s = 0 → g x' = s := by
    apply eventually_all_uIcc ha gd.continuousAt
    rw [gx, uIcc_of_le h.lt.le]
    intro s hs
    rcases hs.2.lt_or_eq with hs' | rfl
    · have hs'' : s ∈ Ico (a x) t := ⟨hs.1, hs'⟩
      filter_upwards [(hc _ hs'').eventually_ne (h.first _ hs'')] with _ hne he
      exact (hne he).elim
    · exact hu_loc
  have hp : ∀ᶠ x' in 𝓝 x, FirstZero (a x') (f x') (g x') := by
    have hlt : ∀ᶠ x' in 𝓝 x, a x' < g x' :=
      ha.eventually_lt gd.continuousAt (by rw [gx]; exact h.lt)
    filter_upwards [hlt, hu, hd.eventually_apply_implicitFunction hk hi] with x' hlt hu he
    refine ⟨hlt, he.trans h.zero, fun s hs hs0 => ?_⟩
    rw [uIcc_of_le hlt.le] at hu
    exact hs.2.ne (hu s ⟨hs.1, hs.2.le⟩ hs0).symm
  constructor
  · filter_upwards [continuousAt_fst.eventually hp, hu_loc] with _ hp he e
    exact hp.eq.trans (he e)
  exact ⟨gd.congr_of_eventuallyEq (hp.mono fun _ hw => hw.eq),
    hp.mono fun _ hw => hw.eq.symm ▸ hw⟩

/-- Stability of a transverse first zero, omitting the local uniqueness conclusion. -/
theorem FirstZero.stable :
    ContDiffAt ℝ k (fun x => firstZero (a x) (f x)) x ∧
    ∀ᶠ x' in 𝓝 x, FirstZero (a x') (f x') (firstZero (a x') (f x')) :=
  (h.stable_graph ha hc hk hd hv).2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
