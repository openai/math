module

public import Mathlib.Analysis.Normed.Module.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.OK

/-!
# Vanishing estimates along filters

`Shrinks` expresses vanishing in ball predicates (e.g., Sobolev balls).
For closed balls this is equivalent to a bound of vanishing radius
(`Shrinks.exists_tendsto`, `Shrinks.exists_tendsto_ok`). The filter
`nullScales` helps choose a common vanishing radius in several estimates
at once. This file also has helpers for rescaling `OK` estimates.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

open Filter Topology

variable {ι κ α β γ : Type*}

/-- Convergence to zero in the sense of a ball predicate. -/
def Shrinks (ball : α → ℝ → Prop) (l : Filter ι) (f : ι → α) : Prop :=
  ∀ ε > 0, ∀ᶠ i in l, ball (f i) ε

/-- Closure of a ball predicate at radius zero, as for closed balls. -/
class AttainsZero (ball : α → ℝ → Prop) : Prop where
  at_zero {x : α} : (∀ r > 0, ball x r) → ball x 0

instance [Norm α] : AttainsZero (@NormBall α _) where
  at_zero := le_of_forall_gt_imp_ge_of_dense

variable {A : α → ℝ → Prop} {B : β → ℝ → Prop} {D : γ → ℝ → Prop}
  {l : Filter ι} {f f' : ι → α} {g : ι → β} {u : ι → γ} {d e s : ι → ℝ} {C : ℝ}

theorem OK.shrinks [BallLike A] (hf : OK A l f d) (hd : Tendsto d l (𝓝 0)) :
    Shrinks A l f :=
  fun _ => hf.small hd

namespace Shrinks

theorem good (hf : Shrinks A l f) : Good A l f :=
  good_iff.mpr ⟨1, zero_lt_one, hf 1 zero_lt_one⟩

theorem of_eventually [BallLike A] (h : ∀ᶠ i in l, A (f i) (d i))
    (hd : Tendsto d l (𝓝 0)) : Shrinks A l f :=
  (OK.of_eventually h).shrinks hd

theorem filter_mono {l' : Filter ι} (hf : Shrinks A l f) (h : l' ≤ l) : Shrinks A l' f :=
  fun ε hε => h (hf ε hε)

theorem comp {k : Filter κ} {j : κ → ι} (hf : Shrinks A l f) (h : Tendsto j k l) :
    Shrinks A k (fun i => f (j i)) :=
  fun ε hε => h.eventually (hf ε hε)

theorem congr (hf : Shrinks A l f) (h : ∀ᶠ i in l, f i = f' i) : Shrinks A l f' := by
  intro ε hε
  filter_upwards [hf ε hε, h] with i hi heq
  rwa [← heq]

theorem imp (hf : Shrinks A l f) (h : ∀ᶠ i in l, ∀ r, A (f i) r → B (g i) r) :
    Shrinks B l g :=
  fun ε hε => (h.and (hf ε hε)).mono fun _ hi => hi.1 _ hi.2

theorem imp_mul (hf : Shrinks A l f) (hC : 0 < C)
    (h : ∀ᶠ i in l, ∀ r, A (f i) r → B (g i) (C * r)) : Shrinks B l g := by
  intro ε hε
  filter_upwards [hf (ε / C) (div_pos hε hC), h] with i hi hi'
  simpa only [mul_div_cancel₀ _ hC.ne'] using hi' _ hi

section

variable [AddCommGroup α] [AddBallLike A]

theorem zero : Shrinks A l (fun _ => 0) :=
  fun _ hε => Eventually.of_forall fun _ => BallLike.mono AddBallLike.zero hε.le

theorem neg (hf : Shrinks A l f) : Shrinks A l (fun i => -f i) :=
  hf.imp (Eventually.of_forall fun _ _ => AddBallLike.neg)

theorem add (hf : Shrinks A l f) (hf' : Shrinks A l f') :
    Shrinks A l (fun i => f i + f' i) := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε), hf' _ (half_pos hε)] with i hi hi'
  simpa only [add_halves] using AddBallLike.add hi hi'

theorem sub (hf : Shrinks A l f) (hf' : Shrinks A l f') :
    Shrinks A l (fun i => f i - f' i) := by
  simp only [sub_eq_add_neg]
  exact hf.add hf'.neg

end

end Shrinks

theorem shrinks_normBall_iff [SeminormedAddCommGroup α] :
    Shrinks NormBall l f ↔ Tendsto f l (𝓝 0) := by
  simp only [Shrinks, NormBall, Metric.nhds_basis_closedBall.tendsto_right_iff,
    Metric.mem_closedBall, dist_zero_right]

section

variable [BallLike A] [AttainsZero A]

private theorem ball_twice_sInf {x : α} {r : ℝ} (hr : A x r) :
    A x (2 * sInf {s | A x s}) ∧ sInf {s | A x s} ≤ r := by
  let S := {s | A x s}
  have hne : S.Nonempty := ⟨_, hr⟩
  have h0 : ∀ s ∈ S, 0 ≤ s := fun _ hs => BallLike.nonneg (show A x _ from hs)
  have hB : BddBelow S := ⟨0, fun _ => h0 _⟩
  have above : ∀ t > sInf S, A x t := by
    intro t ht
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne ht
    exact BallLike.mono (show A x s from hs) hst.le
  refine ⟨?_, csInf_le hB hr⟩
  change A x (2 * sInf S)
  rcases (le_csInf hne h0).eq_or_lt with h | h
  · rw [← h, mul_zero]
    rw [← h] at above
    exact AttainsZero.at_zero above
  · rw [two_mul]
    exact above _ (lt_add_of_pos_right _ h)

theorem Shrinks.exists_tendsto (hf : Shrinks A l f) :
    ∃ d, Tendsto d l (𝓝 0) ∧ ∀ᶠ i in l, A (f i) (d i) := by
  let d i := 2 * sInf {s | A (f i) s}
  refine ⟨d, shrinks_normBall_iff.mp ?_,
    (hf 1 zero_lt_one).mono fun _ hi => (ball_twice_sInf hi).1⟩
  intro ε hε
  filter_upwards [hf _ (half_pos hε)] with i hi
  obtain ⟨hb, hc⟩ := ball_twice_sInf hi
  have hd : 0 ≤ d i := BallLike.nonneg hb
  change ‖d i‖ ≤ ε
  rw [Real.norm_eq_abs, abs_of_nonneg hd]
  exact (le_div_iff₀' zero_lt_two).mp hc

theorem Shrinks.exists_tendsto_ok (hf : Shrinks A l f) :
    ∃ d, Tendsto d l (𝓝 0) ∧ OK A l f d := by
  obtain ⟨d, hd, h⟩ := hf.exists_tendsto
  exact ⟨d, hd, OK.of_eventually h⟩

end

/-- The filter of arbitrarily large scales tending to zero. -/
def nullScales (l : Filter ι) : Filter (ι → ℝ) :=
  Filter.map (Subtype.val : {d : ι → ℝ // Tendsto d l (𝓝 0)} → (ι → ℝ)) atTop

instance : (nullScales l).NeBot := by
  let S := {d : ι → ℝ // Tendsto d l (𝓝 0)}
  have : Nonempty S := ⟨⟨fun _ => 0, tendsto_const_nhds⟩⟩
  have : IsDirectedOrder S := by
    constructor
    intro d e
    refine ⟨⟨fun i => max (d.val i) (e.val i), ?_⟩, ?_, ?_⟩
    · simpa only [max_self] using d.property.max e.property
    · exact fun i => le_max_left ..
    · exact fun i => le_max_right ..
  exact (inferInstance : (atTop : Filter S).NeBot).map _

theorem tendsto_nullScales : ∀ᶠ d in nullScales l, Tendsto d l (𝓝 0) :=
  eventually_map.mpr (Eventually.of_forall Subtype.property)

theorem eventually_nullScales_ge (hd : Tendsto d l (𝓝 0)) :
    ∀ᶠ e in nullScales l, d ≤ e :=
  eventually_map.mpr (eventually_ge_atTop (⟨d, hd⟩ : {d : ι → ℝ // Tendsto d l (𝓝 0)}))

namespace Shrinks

variable [BallLike A] [AttainsZero A]

theorem eventually_bound (hf : Shrinks A l f) :
    ∀ᶠ d in nullScales l, ∀ᶠ i in l, A (f i) (d i) := by
  obtain ⟨d, hd, h⟩ := hf.exists_tendsto
  exact (eventually_nullScales_ge hd).mono fun _ he =>
    h.mono fun i hi => BallLike.mono hi (he i)

theorem eventually_ok (hf : Shrinks A l f) :
    ∀ᶠ d in nullScales l, OK A l f d :=
  hf.eventually_bound.mono fun _ => OK.of_eventually

/-- To transfer vanishing, it suffices to transfer big-O estimates at null scales. -/
theorem of_ok [BallLike B] (hf : Shrinks A l f)
    (h : ∀ d, Tendsto d l (𝓝 0) → OK A l f d → OK B l g d) : Shrinks B l g := by
  obtain ⟨d, hd, hf'⟩ := hf.exists_tendsto_ok
  exact (h d hd hf').shrinks hd

variable [BallLike B] [AttainsZero B]

theorem exists_tendsto_ok₂ (hf : Shrinks A l f) (hg : Shrinks B l g) :
    ∃ d, Tendsto d l (𝓝 0) ∧ OK A l f d ∧ OK B l g d :=
  (tendsto_nullScales.and (hf.eventually_ok.and hg.eventually_ok)).exists

theorem exists_tendsto_ok₃ [BallLike D] [AttainsZero D] (hf : Shrinks A l f)
    (hg : Shrinks B l g) (hu : Shrinks D l u) :
    ∃ d, Tendsto d l (𝓝 0) ∧ OK A l f d ∧ OK B l g d ∧ OK D l u d :=
  (tendsto_nullScales.and (hf.eventually_ok.and (hg.eventually_ok.and hu.eventually_ok))).exists

end Shrinks

/-- Absolute homogeneity for a ball predicate. -/
class SMulBallLike [SMul ℝ α] (ball : α → ℝ → Prop) : Prop where
  smul {x : α} {r : ℝ} : ball x r → ∀ c : ℝ, ball (c • x) (|c| * r)

instance [SeminormedAddCommGroup α] [NormedSpace ℝ α] :
    SMulBallLike (@NormBall α _) where
  smul hx c := (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left hx (abs_nonneg c))

namespace OK

section

variable [SMul ℝ α] [SMulBallLike A]

theorem abs_smul (hf : OK A l f d) (s : ι → ℝ) :
    OK A l (fun i => s i • f i) (fun i => |s i| * d i) := by
  obtain ⟨c, hc, hf⟩ := hf
  refine ⟨c, hc, ?_⟩
  filter_upwards [hf] with i hi
  rw [mul_left_comm]
  exact SMulBallLike.smul hi _

theorem rescale (hf : OK A l f (fun i => |s i| * d i)) (hs : ∀ᶠ i in l, s i ≠ 0) :
    OK A l (fun i => (s i)⁻¹ • f i) d := by
  obtain ⟨c, hc, hf⟩ := hf.abs_smul (fun i => (s i)⁻¹)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hf, hs] with i hi hi'
  rwa [abs_inv, inv_mul_cancel_left₀ (abs_ne_zero.mpr hi')] at hi

variable [BallLike A]

theorem rescale_of_nonneg (hf : OK A l f (fun i => |s i| * d i))
    (hd : ∀ᶠ i in l, 0 ≤ d i) : OK A l (fun i => (s i)⁻¹ • f i) d := by
  apply (hf.abs_smul (fun i => (s i)⁻¹)).mono
  filter_upwards [hd] with i hi
  by_cases h : s i = 0
  · rwa [h, abs_zero, zero_mul, mul_zero]
  · rw [abs_inv, inv_mul_cancel_left₀ (abs_ne_zero.mpr h)]

theorem smul_left (hs : OK NormBall l s d) (hf : OK A l f e) :
    OK A l (fun i => s i • f i) (fun i => d i * e i) := by
  apply hs.imp_prod hf zero_lt_one
  refine Eventually.of_forall fun _ _ _ hs hf => ?_
  rw [one_mul]
  exact BallLike.mono (SMulBallLike.smul hf _)
    (mul_le_mul_of_nonneg_right hs (BallLike.nonneg hf))

theorem smul_good (hs : OK NormBall l s d) (hf : Good A l f) :
    OK A l (fun i => s i • f i) d := by
  simpa only [mul_one] using hs.smul_left hf

theorem good_smul (hs : Good NormBall l s) (hf : OK A l f d) :
    OK A l (fun i => s i • f i) d := by
  simpa only [one_mul] using hs.smul_left hf

end

theorem of_rescale [MulAction ℝ α] [SMulBallLike A]
    (hf : OK A l (fun i => (s i)⁻¹ • f i) d) (hs : ∀ᶠ i in l, s i ≠ 0) :
    OK A l f (fun i => |s i| * d i) :=
  (hf.abs_smul s).congr (hs.mono fun _ hi => smul_inv_smul₀ hi _)

end OK

section

variable [SeminormedAddCommGroup α]

theorem good_normBall_iff :
    Good NormBall l f ↔ l.IsBoundedUnder (· ≤ ·) fun i => ‖f i‖ := by
  constructor
  · intro hf
    obtain ⟨c, _, hc⟩ := hf.bound
    exact ⟨c, hc⟩
  · rintro ⟨_, h⟩
    exact OK.of_bound h

theorem good_normBall_of_tendsto {x : α} (hf : Tendsto f l (𝓝 x)) :
    Good NormBall l f :=
  good_normBall_iff.mpr hf.norm.isBoundedUnder_le

end

section

variable [SMul ℝ α] [BallLike A] [SMulBallLike A]

theorem Shrinks.smul_good (hs : Shrinks NormBall l s) (hf : Good A l f) :
    Shrinks A l (fun i => s i • f i) :=
  hs.of_ok fun _ _ h => h.smul_good hf

theorem OK.smul_shrinks (hs : Good NormBall l s) (hf : Shrinks A l f) :
    Shrinks A l (fun i => s i • f i) := by
  obtain ⟨_, hc, hs⟩ := hs.bound
  apply hf.imp_mul hc
  exact hs.mono fun _ hi _ hr => BallLike.mono (SMulBallLike.smul hr _)
    (mul_le_mul_of_nonneg_right hi (BallLike.nonneg hr))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
