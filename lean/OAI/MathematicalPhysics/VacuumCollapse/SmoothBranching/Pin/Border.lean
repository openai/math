module

public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.Normed.Module.HahnBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Pin dynamics on a periodic strip

This file packages the dynamical part of our pin persistence
argument. The strip corresponds to a sequence of short returns
in corrected phase coordinates, repeated with some period, near a
sequence of tangencies. In order of development:

* Cyclic pair argument by bordered continuation,
  culminating in `Strip.Valid.gains`. Takes cone hypotheses.
* Uniform cone lemma `Strip.Coherent.valid`. This works also for
  non-periodic solutions.
* Read off the pin statuses assuming a relation between the
  strip and the actual geometry, in `Lift.LoopOK`.

In this file `gain` is a frequency ratio (corrected, and depends
on the choice of momentum normalization). On a cycle, their
product should be the actual full-period frequency ratio,
i.e. inverse `mult`. Expansion time.

# Finite cyclic bordering argument

We separate the qualitative contact argument comparing a pair of pin
cycles from its uniform estimates (cone etc.). It's useful that the
argument here is *classical* at any finite cyclic length; eventually
we'll take the length and all inputs nonstandard.

We solve a bordered fixed point problem on the cycle with extra
unknown `d` = common drift. We will have a cone estimate from tangency
control (Xd2) applicable to differences of solutions, and also to the
linearized bordered problem.

This gives interpolation through bordered solutions by ordinary IFT.
The contact multiplier controls `d'` along the interpolation; a Rolle
argument gives test points in the interior. Since the gain
varies strictly, this determines the endpoint signs strictly.
This is our finite cyclic alternative to using
locally invariant center graphs in Xd2; it uses similar cone
control and the same mechanism (center displacement strictly bends as
seen from contact and frequency variation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Border

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open Set Filter Topology
open scoped FastInstances

@[expose] public section

/-- Regular contact and gain at a point for one step.
No uniform derivative estimates on contact are needed along
the sequence; only pointwise C¹. -/
structure Regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (gain : E → ℝ) (α β : E → E →L[ℝ] ℝ) (drift x : E) : Prop where
  cd : ContDiffAt ℝ 1 F x
  contact_cd : ContDiffAt ℝ 1 α x
  end_cd : ContDiffAt ℝ 1 β (F x)
  gain_cd : ContDiffAt ℝ 1 gain x
  gain_pos : 0 < gain x
  drift_pos : 0 < β (F x) drift
  eqn : ∀ v, α x v = gain x * β (F x) (fderiv ℝ F x v)

end

/-- A cyclic system with drift and gauge. `s` is the admissible set
of tuples and drifts. -/
structure Data (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  next : Equiv.Perm ι
  F : ι → E → E
  gain : ι → E → ℝ
  contact : ι → E → E →L[ℝ] ℝ
  drift : ι → E
  read : ι
  gauge : E →L[ℝ] ℝ
  s : Set ((ι → E) × ℝ)

namespace Data

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Data ι E)

def mark (x : (ι → E) × ℝ) : ℝ := D.gauge (x.1 D.read)

/-- A tuple solves the recurrence with common drift. -/
structure Sol (x : (ι → E) × ℝ) : Prop where
  mem : x ∈ D.s
  step : ∀ i, D.F i (x.1 i) = x.1 (D.next i) + x.2 • D.drift i

def LinearSol (x y : (ι → E) × ℝ) : Prop :=
  ∀ i, fderiv ℝ (D.F i) (x.1 i) (y.1 i) = y.1 (D.next i) + y.2 • D.drift i

abbrev Regular (i : ι) :=
  Border.Regular (D.F i) (D.gain i) (D.contact i) (D.contact (D.next i)) (D.drift i)

/-- Assumptions include qualitative cone control (to be obtained
uniformly exploiting frozen hyperbolicity). -/
structure Valid (lo hi : (ι → E) × ℝ) : Prop where
  compact : IsCompact D.s
  regular : ∀ x ∈ D.s, ∀ i, D.Regular i (x.1 i)
  low : D.Sol lo
  high : D.Sol hi
  low_zero : lo.2 = 0
  high_zero : hi.2 = 0
  lt : D.mark lo < D.mark hi
  inside : ∀ x, D.Sol x → D.mark x ∈ Icc (D.mark lo) (D.mark hi) → x ∈ interior D.s
  uniq : ∀ x y, D.Sol x → D.Sol y → D.mark x = D.mark y → x = y
  mono : ∀ x y, D.Sol x → D.Sol y → D.mark x < D.mark y →
    ∀ i, D.gain i (x.1 i) < D.gain i (y.1 i)
  kernel : ∀ x y, D.Sol x → D.LinearSol x y → D.mark y = 0 → y = 0
  positive : ∀ x y, D.Sol x → D.LinearSol x y → 0 < D.mark y →
    ∀ i, 0 < D.contact i (x.1 i) (y.1 i)

end Data

/-!
Informal cyclic argument: along the interpolated path, put
`uᵢ = αᵢ(xᵢ)(xᵢ')`, positive by hypothesis, with `α = contact`.
Then `uᵢ = gainᵢ (u_next + rᵢ d' + O(d))` by contact and the
bordered return equation `Fᵢ(xᵢ) = x_next + d vᵢ`; the error
comes from evaluating `α_next` at different points. Here
`rᵢ = α_next(Fᵢ(xᵢ))(vᵢ)` is positive. So for suitable `K`, testing
at points where `d' = ±K|d|` bounds the gain products at those
points by 1 in the respective directions.
-/

lemma rolle_aux {a b c : ℝ} {f f' : ℝ → ℝ}
    (hc : c ∈ Ioo a b) (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (ha : f a = 0) (hb : f b = 0) (h : 0 ≤ f c) (K : ℝ) :
    ∃ t ∈ Ioo a b, f' t = K * |f t| := by
  let g t := f t * Real.exp (-K * t)
  have hg t (ht : t ∈ Icc a b) : HasDerivAt g ((f' t - K * f t) * Real.exp (-K * t)) t := by
    convert! (hf t ht).mul (((hasDerivAt_id' t).const_mul (-K)).exp) using 1
    ring
  have hgc : 0 ≤ g c := mul_nonneg h (Real.exp_pos _).le
  obtain ⟨t, ht, hm⟩ : ∃ t ∈ Ioo a b, IsMaxOn g (Icc a b) t := by
    obtain ⟨t, ⟨hl, hr⟩, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_, Ioo_subset_Icc_self hc⟩
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    by_cases ht : g t ≤ g c
    · exact ⟨_, hc, fun _ hx => (hm hx).trans ht⟩
    · have hp := hgc.trans_lt (not_le.mp ht)
      have hn : f t ≠ 0 := fun h' => hp.ne' (by simp [g, h'])
      exact ⟨t, ⟨hl.lt_of_ne (ne_of_apply_ne f (ha.symm ▸ Ne.symm hn)),
        hr.lt_of_ne (ne_of_apply_ne f (hb.symm ▸ hn))⟩, hm⟩
  have hp : 0 ≤ g t := hgc.trans (hm (Ioo_subset_Icc_self hc))
  refine ⟨t, ht, ?_⟩
  rw [abs_of_nonneg (nonneg_of_mul_nonneg_left hp (Real.exp_pos _))]
  have he := (hm.isLocalMax (Icc_mem_nhds ht.1 ht.2)).hasDerivAt_eq_zero
    (hg _ (Ioo_subset_Icc_self ht))
  exact sub_eq_zero.mp (mul_eq_zero.mp he |>.resolve_right (Real.exp_ne_zero _))

/-- Rolle with absolute value drift. -/
lemma rolle {a b : ℝ} {f f' : ℝ → ℝ}
    (hab : a < b) (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (ha : f a = 0) (hb : f b = 0) (K : ℝ) :
    ∃ t ∈ Ioo a b, f' t = K * |f t| := by
  obtain ⟨c, hc⟩ := nonempty_Ioo.mpr hab
  rcases le_total 0 (f c) with h|h
  · exact rolle_aux hc hf ha hb h K
  · simpa only [abs_neg, neg_mul, neg_inj] using rolle_aux (f := fun t => -f t)
      (f' := fun t => -f' t) hc (fun t ht => (hf t ht).neg) (neg_eq_zero.mpr ha)
      (neg_eq_zero.mpr hb) (neg_nonneg.mpr h) (-K)

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

lemma lift_local {A : X → X} {x : X}
    (hcd : ContDiffAt ℝ 1 A x)
    (hker : ∀ v, fderiv ℝ A x v = 0 → v = 0) :
    ∃ g, g (A x) = x ∧ ContDiffAt ℝ 1 g (A x) ∧ ∀ᶠ y in 𝓝 (A x), A (g y) = y := by
  let L := (fderiv ℝ A x).toLinearMap
  let T := (L.linearEquivOfInjective
    ((injective_iff_map_eq_zero L).mpr hker) rfl).toContinuousLinearEquiv
  have hT : HasFDerivAt A (T : X →L[ℝ] X) x :=
    (hcd.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨_, hcd.localInverse_apply_image hT one_ne_zero, hcd.to_localInverse hT one_ne_zero,
    (hcd.hasStrictFDerivAt' hT one_ne_zero).eventually_right_inverse⟩

/-- Lift a curve by uniquely continuing regular preimages inside a compact set. -/
lemma lift_interval {A : X → X} {s : Set X} (hs : IsCompact s)
    {c : ℝ → X} (hc : ContDiff ℝ 1 c) {a b : ℝ} (hab : a ≤ b)
    (hcd : ∀ x ∈ s, ContDiffAt ℝ 1 A x)
    (hgood : ∀ t ∈ Icc a b, ∀ x ∈ s, A x = c t →
      x ∈ interior s ∧ ∀ v, fderiv ℝ A x v = 0 → v = 0)
    (huniq : ∀ t, ∀ x ∈ s, ∀ y ∈ s, A x = c t → A y = c t → x = y)
    (hstart : c a ∈ A '' s) :
    ∃ p : ℝ → X, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 p t ∧
      ∀ᶠ r in 𝓝 t, p r ∈ s ∧ A (p r) = c r := by
  let u := c ⁻¹' (A '' s)
  have hu : IsClosed u := (hs.image_of_continuousOn
    (fun x hx => (hcd x hx).continuousAt.continuousWithinAt)).isClosed.preimage hc.continuous
  let p t := Classical.epsilon fun x => x ∈ s ∧ A x = c t
  have hp t (ht : t ∈ u) : p t ∈ s ∧ A (p t) = c t := Classical.epsilon_spec ht
  have step t (ht : t ∈ Icc a b) (hu' : t ∈ u) :
      t ∈ interior u ∧ ContDiffAt ℝ 1 p t := by
    rcases hu' with ⟨x, hx, he⟩
    obtain ⟨hi, hk⟩ := hgood t ht x hx he
    obtain ⟨g, hg, hcd', hev⟩ := lift_local (hcd _ hx) hk
    rw [he] at hg hcd' hev
    have h : ∀ᶠ r in 𝓝 t, g (c r) ∈ s ∧ A (g (c r)) = c r := by
      rw [← hg] at hi
      exact hc.continuous.continuousAt.eventually
        ((hcd'.continuousAt.eventually_mem (mem_interior_iff_mem_nhds.mp hi)).and hev)
    refine ⟨mem_interior_iff_mem_nhds.mpr (h.mono fun _ H => ⟨_, H⟩),
      (hcd'.comp t hc.contDiffAt).congr_of_eventuallyEq ?_⟩
    filter_upwards [h] with r hr
    obtain ⟨hy, he'⟩ := hp r ⟨_, hr⟩
    exact huniq _ _ hy _ hr.1 he' hr.2
  have sub : Icc a b ⊆ interior u := by
    have ha := left_mem_Icc.mpr hab
    apply isPreconnected_Icc.subset_of_closure_inter_subset isOpen_interior
      ⟨_, ha, (step _ ha hstart).1⟩
    exact fun t ht => (step _ ht.2 (closure_minimal interior_subset hu ht.1)).1
  refine ⟨p, fun t ht => ⟨(step _ ht (interior_subset (sub ht))).2, ?_⟩⟩
  exact (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp (sub ht))).mono hp

end

namespace Data

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Data ι E)
local notation "X" => ((ι → E) × ℝ)

def residual (x : X) : X :=
  ((fun i => D.F i (x.1 i) - (x.1 (D.next i) + x.2 • D.drift i)), D.mark x)

lemma residual_eq {x : X} (hx : x ∈ D.s) {t : ℝ} :
    D.residual x = (0, t) ↔ D.Sol x ∧ D.mark x = t := by
  rw [residual, Prod.mk.injEq, and_congr_left_iff]
  intro _
  exact ⟨fun h => ⟨hx, fun i => sub_eq_zero.mp (congrFun h i)⟩,
    fun h => funext fun i => sub_eq_zero.mpr (h.step i)⟩

def proj (i : ι) : X →L[ℝ] E :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ..)

def lin (x : X) : X →L[ℝ] X :=
  (ContinuousLinearMap.pi fun i =>
    (fderiv ℝ (D.F i) (x.1 i)).comp (proj i) -
      (proj (D.next i) + (ContinuousLinearMap.snd ..).smulRight (D.drift i))).prod
    (D.gauge.comp (proj D.read))

lemma linear_of_lin_eq {x y : X} {t : ℝ} (h : D.lin x y = (0, t)) :
    D.LinearSol x y ∧ D.mark y = t :=
  ⟨fun i => sub_eq_zero.mp (congrFun (congrArg Prod.fst h) i), congrArg Prod.snd h⟩

variable [Fintype ι]

lemma residual_cd {x : X} (h : ∀ i, D.Regular i (x.1 i)) :
    ContDiffAt ℝ 1 D.residual x := by
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    apply ContDiffAt.sub
    · exact (h i).cd.comp (f := proj i) x (proj (E := E) i).contDiff.contDiffAt
    · apply ContDiffAt.add
      · exact (proj (E := E) (D.next i)).contDiff.contDiffAt
      · apply ContDiffAt.smul
        · exact contDiff_snd.contDiffAt
        · exact contDiffAt_const
  · exact (D.gauge.comp (proj D.read)).contDiff.contDiffAt

lemma residual_der {x : X} (h : ∀ i, D.Regular i (x.1 i)) :
    HasFDerivAt D.residual (D.lin x) x := by
  apply HasFDerivAt.prodMk
  · apply hasFDerivAt_pi.mpr
    intro i
    exact (((h i).cd.differentiableAt one_ne_zero).hasFDerivAt.comp x
      (proj i).hasFDerivAt).sub
        ((proj (D.next i)).hasFDerivAt.add ((hasFDerivAt_snd ..).smul_const _))
  · exact (D.gauge.comp (proj D.read)).hasFDerivAt

structure Path (a b : ℝ) (p : ℝ → X) : Prop where
  cd : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 p t
  sol : ∀ t ∈ Icc a b, D.Sol (p t)
  mark : ∀ t ∈ Icc a b, D.mark (p t) = t
  tangent : ∀ t ∈ Icc a b, D.LinearSol (p t) (deriv p t) ∧ D.mark (deriv p t) = 1

variable {D} {lo hi : (ι → E) × ℝ}

lemma Valid.path [FiniteDimensional ℝ E] (h : D.Valid lo hi) :
    ∃ p, D.Path (D.mark lo) (D.mark hi) p := by
  refine Exists.elim (lift_interval h.compact (contDiff_const.prodMk contDiff_id)
    h.lt.le (fun _ hx => D.residual_cd (h.regular _ hx)) ?good ?uniq
    ⟨_, h.low.mem, (D.residual_eq h.low.mem).mpr ⟨h.low, rfl⟩⟩) ?main
  case main =>
    intro p hp
    refine ⟨p, fun t ht => (hp t ht).1, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨hs, he⟩ := (hp t ht).2.self_of_nhds
      exact ((D.residual_eq hs).mp he).1
    · intro t ht
      obtain ⟨hs, he⟩ := (hp t ht).2.self_of_nhds
      exact ((D.residual_eq hs).mp he).2
    · intro t ht
      obtain ⟨hc, hev⟩ := hp t ht
      have hd := (D.residual_der (h.regular _ hev.self_of_nhds.1)).comp_hasDerivAt t
        ((hc.differentiableAt one_ne_zero).hasDerivAt)
      have ht' : HasDerivAt (fun r => ((0, r) : X)) (0, 1) t :=
        (ContinuousLinearMap.inr ℝ (ι → E) ℝ).hasFDerivAt.hasDerivAt
      exact D.linear_of_lin_eq (hd.unique
        (ht'.congr_of_eventuallyEq (hev.mono fun _ hr => hr.2)))
  · intro t ht x hx he
    obtain ⟨hs, he⟩ := (D.residual_eq hx).mp he
    refine ⟨h.inside _ hs (he.symm ▸ ht), ?_⟩
    rw [(D.residual_der (h.regular _ hx)).fderiv]
    intro y hy
    obtain ⟨hd, hm⟩ := D.linear_of_lin_eq hy
    exact h.kernel _ _ hs hd hm
  · intro _ _ hx _ hy he hf
    obtain ⟨hs, he⟩ := (D.residual_eq hx).mp he
    obtain ⟨ht, hf⟩ := (D.residual_eq hy).mp hf
    exact h.uniq _ _ hs ht (he.trans hf.symm)

lemma error_bound {s : Set ℝ} (hs : IsCompact s) {x y u : ℝ → E}
    (hx : ContinuousOn x s) (hy : ContinuousOn y s) (hu : ContinuousOn u s)
    {e : E} {d : ℝ → ℝ} (hd : ∀ t ∈ s, x t = y t + d t • e) {α : E → E →L[ℝ] ℝ}
    (hα : ∀ t ∈ s, ContDiffAt ℝ 1 α (x t)) (hβ : ∀ t ∈ s, ContDiffAt ℝ 1 α (y t))
    (hp : ∀ t ∈ s, 0 < α (x t) e) :
    ∃ C, ∀ K : ℝ, C ≤ K → ∀ t ∈ s,
      |α (x t) (u t) - α (y t) (u t)| ≤ K * |d t| * α (x t) e := by
  have hl : LocallyLipschitzOn (x '' s ∪ y '' s) α := by
    intro z hz
    have h : ContDiffAt ℝ 1 α z := by
      rcases hz with (⟨_, ht, rfl⟩ | ⟨_, ht, rfl⟩)
      · exact hα _ ht
      · exact hβ _ ht
    obtain ⟨K, t, ht, hl⟩ := h.exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hl⟩
  obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith_of_compact
    ((hs.image_of_continuousOn hx).union (hs.image_of_continuousOn hy))
  have hr : ContinuousOn (fun t => α (x t) e) s :=
    ContinuousOn.clm_apply (fun t ht =>
      (hα t ht).continuousAt.comp_continuousWithinAt (hx t ht)) continuousOn_const
  obtain ⟨C, hC⟩ := hs.bddAbove_image (show
    ContinuousOn (fun t => (L : ℝ) * ‖e‖ * ‖u t‖ / α (x t) e) s from
    (continuousOn_const.mul hu.norm).div hr (fun _ ht => (hp _ ht).ne'))
  refine ⟨C, fun K hK t ht => ?_⟩
  calc
    _ ≤ ‖α (x t) - α (y t)‖ * ‖u t‖ := (α (x t) - α (y t)).le_opNorm _
    _ ≤ (L : ℝ) * ‖x t - y t‖ * ‖u t‖ :=
        mul_le_mul_of_nonneg_right
          (hL.norm_sub_le (.inl ⟨_, ht, rfl⟩) (.inr ⟨_, ht, rfl⟩)) (norm_nonneg _)
    _ = ((L : ℝ) * ‖e‖ * ‖u t‖) * |d t| := by
        rw [hd t ht, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        ring
    _ ≤ (K * α (x t) e) * |d t| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact (div_le_iff₀ (hp t ht)).mp ((hC ⟨_, ht, rfl⟩).trans hK)
    _ = _ := mul_right_comm ..

def ErrorOK (D : Data ι E) (x y : X) (i : ι) (K : ℝ) : Prop :=
  |D.contact (D.next i) (D.F i (x.1 i)) (y.1 (D.next i)) -
    D.contact (D.next i) (x.1 (D.next i)) (y.1 (D.next i))|
    ≤ K * |x.2| * D.contact (D.next i) (D.F i (x.1 i)) (D.drift i)

lemma Valid.balance (h : D.Valid lo hi)
    {x y : X} (hx : D.Sol x) (hm : D.mark x ∈ Ioo (D.mark lo) (D.mark hi))
    (hy : D.LinearSol x y) (hy' : 0 < D.mark y)
    {K : ℝ} (he : ∀ i, D.ErrorOK x y i K) :
    (y.2 = K * |x.2| → ∏ i, D.gain i (lo.1 i) < 1) ∧
    (y.2 = -K * |x.2| → 1 < ∏ i, D.gain i (hi.1 i)) := by
  let u i := D.contact i (x.1 i) (y.1 i)
  have hu : ∀ i, 0 < u i := h.positive _ _ hx hy hy'
  have hp : 0 < ∏ i, u i := Finset.prod_pos fun i _ => hu i
  have hn : Finset.univ.Nonempty := ⟨D.read, Finset.mem_univ _⟩
  have hr := h.regular _ hx.mem
  have eqn i : u i = D.gain i (x.1 i) *
      (D.contact (D.next i) (D.F i (x.1 i)) (y.1 (D.next i)) +
      y.2 * D.contact (D.next i) (D.F i (x.1 i)) (D.drift i)) := by
    rw [show u i = _ from (hr i).eqn (y.1 i), hy i, map_add, map_smul, smul_eq_mul]
  constructor
  · intro hd
    have hh i : D.gain i (lo.1 i) * u (D.next i) < u i := by
      rw [eqn i, hd]
      refine (mul_lt_mul_of_pos_right (h.mono _ _ h.low hx hm.1 i) (hu _)).trans_le ?_
      apply mul_le_mul_of_nonneg_left _ (hr i).gain_pos.le
      exact sub_le_iff_le_add'.mp ((le_abs_self _).trans ((abs_sub_comm ..).trans_le (he i)))
    have hh' := Finset.prod_lt_prod_of_nonempty₀
      (fun i _ => mul_pos (h.regular _ h.low.mem i).gain_pos (hu _))
      (fun i _ => hh i) hn
    rw [Finset.prod_mul_distrib, Equiv.prod_comp D.next u] at hh'
    exact (mul_lt_mul_iff_of_pos_right hp).mp (by simpa only [one_mul])
  · intro hd
    have hh i : u i < D.gain i (hi.1 i) * u (D.next i) := by
      rw [eqn i, hd, neg_mul, neg_mul, ← sub_eq_add_neg]
      refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right (h.mono _ _ hx h.high hm.2 i) (hu _))
      exact mul_le_mul_of_nonneg_left (sub_le_comm.mp (le_of_abs_le (he i))) (hr i).gain_pos.le
    have hh' := Finset.prod_lt_prod_of_nonempty₀ (fun i _ => hu i) (fun i _ => hh i) hn
    rw [Finset.prod_mul_distrib, Equiv.prod_comp D.next u] at hh'
    exact (mul_lt_mul_iff_of_pos_right hp).mp (by simpa only [one_mul])

lemma Valid.path_bound (h : D.Valid lo hi) {p}
    (hp : D.Path (D.mark lo) (D.mark hi) p) :
    ∃ K, ∀ t ∈ Icc (D.mark lo) (D.mark hi), ∀ i, D.ErrorOK (p t) (deriv p t) i K := by
  let s := Icc (D.mark lo) (D.mark hi)
  have hc i : ContinuousOn (fun t => (p t).1 i) s :=
    (proj i).continuous.comp_continuousOn fun t ht =>
      (hp.cd t ht).continuousAt.continuousWithinAt
  have hd : ContinuousOn (deriv p) s :=
    fun t ht => (show ContinuousAt (deriv p) t from
      ((hp.cd t ht).continuousAt_fderiv one_ne_zero).clm_apply
        (continuousAt_const (y := (1 : ℝ)))).continuousWithinAt
  have hr t ht := h.regular _ (hp.sol t ht).mem
  have hbound i : ∃ C, ∀ K, C ≤ K → ∀ t ∈ s, D.ErrorOK (p t) (deriv p t) i K := by
    exact error_bound isCompact_Icc
      (x := fun t => D.F i ((p t).1 i))
      (fun t ht => (hr t ht i).cd.continuousAt.comp_continuousWithinAt
        (f := fun t => (p t).1 i) (hc i t ht))
      (hc (D.next i))
      ((proj (D.next i)).continuous.comp_continuousOn hd)
      (d := fun t => (p t).2)
      (fun t ht => (hp.sol t ht).step i)
      (fun t ht => (hr t ht i).end_cd)
      (fun t ht => (hr t ht _).contact_cd)
      (fun t ht => (hr t ht i).drift_pos)
  choose C hC using hbound
  obtain ⟨K, hK⟩ := (finite_range C).bddAbove
  exact ⟨K, fun t ht i => hC i K (hK (mem_range_self i)) _ ht⟩

/-- In a cyclic pair, the two full gains are strictly separated by 1. -/
theorem Valid.gains [FiniteDimensional ℝ E] (h : D.Valid lo hi) :
    ∏ i, D.gain i (lo.1 i) < 1 ∧ 1 < ∏ i, D.gain i (hi.1 i) := by
  obtain ⟨p, hp⟩ := h.path
  have hd : ∀ t ∈ Icc (D.mark lo) (D.mark hi),
      HasDerivAt (fun r => (p r).2) (deriv p t).2 t :=
    fun t ht => (ContinuousLinearMap.snd ℝ (ι → E) ℝ).hasFDerivAt.comp_hasDerivAt t
      ((hp.cd t ht).differentiableAt one_ne_zero).hasDerivAt
  have hl : (p (D.mark lo)).2 = 0 := by
    have ht := left_mem_Icc.mpr h.lt.le
    rw [h.uniq _ _ (hp.sol _ ht) h.low (hp.mark _ ht), h.low_zero]
  have hr : (p (D.mark hi)).2 = 0 := by
    have ht := right_mem_Icc.mpr h.lt.le
    rw [h.uniq _ _ (hp.sol _ ht) h.high (hp.mark _ ht), h.high_zero]
  obtain ⟨K, hK⟩ := h.path_bound hp
  have test (t) (ht : t ∈ Ioo (D.mark lo) (D.mark hi)) :=
    let ht' := Ioo_subset_Icc_self ht
    h.balance (hp.sol t ht') (by rwa [hp.mark t ht']) (hp.tangent t ht').1
      (by rw [(hp.tangent t ht').2]; exact zero_lt_one) (hK t ht')
  constructor
  · obtain ⟨t, ht, he⟩ := rolle h.lt hd hl hr K
    exact (test t ht).1 he
  · obtain ⟨t, ht, he⟩ := rolle h.lt hd hl hr (-K)
    exact (test t ht).2 he

end Data

/-! ## Application on a periodic strip -/

open Function

@[expose] public section

/-- A step with reference, drift and gauge choices.
Index the drift by the *outgoing* seam: the transition into this
seam uses this drift. -/
structure Step (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  F : E → E
  gain : E → ℝ
  contact : E → E →L[ℝ] ℝ
  ref : E
  drift : E
  gauge : E →L[ℝ] ℝ

structure Strip (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  step : ℤ → Step E
  n : ℕ
  radius : ℝ

namespace Strip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Strip E)

def InTube (i : ℤ) (x : E) : Prop :=
  dist x (S.step i).ref ≤ S.radius

def mark (x : ℤ → E) : ℝ := (S.step 0).gauge (x 0)

def Regular (i : ℤ) :=
  Border.Regular (S.step i).F (S.step i).gain (S.step i).contact
    (S.step (i+1)).contact (S.step (i+1)).drift

structure Sol (x : ℤ → E) (d : ℝ) : Prop where
  tube : ∀ i, S.InTube i (x i)
  step : ∀ i, (S.step i).F (x i) = x (i+1) + d • (S.step (i+1)).drift

/-- The quantitative cone for comparing two solutions. -/
structure Before (C : ℝ) (x y : ℤ → E) (d e : ℝ) : Prop where
  lt : ∀ i, (S.step i).gauge (x i) < (S.step i).gauge (y i)
  bound : ∀ i, max (dist (x i) (y i)) |d - e| ≤ C * (S.step i).gauge (y i - x i)
  contact : ∀ i, dist (x i) (y i) ≤ C * (S.step i).contact (y i) (y i - x i)
  gain : ∀ i, (S.step i).gain (x i) < (S.step i).gain (y i)

/-- Linearized recurrence through the tube. -/
structure LinSol (x y : ℤ → E) (e : ℝ) : Prop where
  tube : ∀ i, S.InTube i (x i)
  step : ∀ i, fderiv ℝ (S.step i).F (x i) (y i) = y (i+1) + e • (S.step (i+1)).drift
  bounded : ∃ R, ∀ i, ‖y i‖ ≤ R
  periodic : e ≠ 0 → Periodic y S.n

structure Positive (x y : ℤ → E) : Prop where
  mark : 0 < S.mark y
  contact : ∀ i, 0 < (S.step i).contact (x i) (y i)
  gain : ∀ i, 0 < fderiv ℝ (S.step i).gain (x i) (y i)

/-- Cone hypotheses on a strip. -/
structure Valid (C : ℝ) : Prop where
  n_pos : 0 < S.n
  radius_pos : 0 < S.radius
  pos : 0 < C
  period : Periodic S.step S.n
  regular : ∀ i z, S.InTube i z → S.Regular i z
  order : ∀ x y d e, S.Sol x d → S.Sol y e → (d ≠ e → Periodic (y - x) S.n) →
    x = y ∧ d = e ∨ S.Before C x y d e ∨ S.Before C y x e d
  linear : ∀ x y e, S.LinSol x y e → y = 0 ∧ e = 0 ∨ S.Positive x y ∨ S.Positive x (-y)

/-- A pair very close compared to the allowed tube. -/
def Tight (C : ℝ) (x y : ℤ → E) : Prop :=
  ∀ i, dist (x i) (S.step i).ref + C * (S.step i).gauge (y i - x i) < S.radius

def total (x : ℤ → E) : ℝ :=
  ∏ j ∈ Finset.range S.n, (S.step j).gain (x j)

variable {S} {C : ℝ} {x y : ℤ → E} {d e : ℝ}

lemma mark_neg : S.mark (-y) = -S.mark y := map_neg ..

lemma Before.mark_lt (h : S.Before C x y d e) : S.mark x < S.mark y := h.lt _

lemma Valid.uniq (h : S.Valid C) (hx : S.Sol x d) (hy : S.Sol y e)
    (hp : d ≠ e → Periodic (y - x) S.n) (hm : S.mark x = S.mark y) :
    x = y ∧ d = e := by
  rcases h.order _ _ _ _ hx hy hp with hxy|hxy|hxy
  · exact hxy
  · exact absurd hm hxy.mark_lt.ne
  · exact absurd hm hxy.mark_lt.ne'

lemma Valid.before (h : S.Valid C) (hx : S.Sol x d) (hy : S.Sol y e)
    (hp : d ≠ e → Periodic (y - x) S.n) (hm : S.mark x < S.mark y) :
    S.Before C x y d e := by
  rcases h.order _ _ _ _ hx hy hp with ⟨rfl, _⟩|hxy|hxy
  · exact (lt_irrefl _ hm).elim
  · exact hxy
  · exact (lt_asymm hm hxy.mark_lt).elim

lemma Valid.bound (h : S.Valid C) (hx : S.Sol x d) (hy : S.Sol y e)
    (hp : d ≠ e → Periodic (y - x) S.n) (hm : S.mark x ≤ S.mark y) (i : ℤ) :
    max (dist (x i) (y i)) |d - e| ≤ C * (S.step i).gauge (y i - x i) := by
  rcases hm.eq_or_lt with he|hlt
  · obtain ⟨rfl, rfl⟩ := h.uniq hx hy hp he
    rw [sub_self, sub_self, abs_zero, dist_self, map_zero, mul_zero]
    exact max_le le_rfl le_rfl
  · exact (h.before hx hy hp hlt).bound i

lemma Valid.lin_kernel (h : S.Valid C) (hy : S.LinSol x y e) (hm : S.mark y = 0) :
    y = 0 ∧ e = 0 := by
  rcases h.linear _ _ _ hy with h'|h'|h'
  · exact h'
  · exact absurd hm h'.mark.ne'
  · exact absurd (by rw [mark_neg, hm, neg_zero]) h'.mark.ne'

lemma Valid.lin_positive (h : S.Valid C) (hy : S.LinSol x y e) (hm : 0 < S.mark y) :
    S.Positive x y := by
  rcases h.linear _ _ _ hy with ⟨rfl, _⟩|h'|h'
  · exact absurd (show S.mark 0 = 0 from map_zero _) hm.ne'
  · exact h'
  · exact absurd h'.mark (by rw [mark_neg]; exact (neg_neg_of_pos hm).not_gt)

end Strip

end

namespace Strip

open scoped Fin.CommRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Strip E} {C : ℝ}

/-- Any bordered solution between a tight pair is strictly inside the tube. -/
lemma Valid.strict (h : S.Valid C) {x y z : ℤ → E} {d : ℝ}
    (hx : S.Sol x 0) (px : Periodic x S.n) (hy : S.Sol y 0) (py : Periodic y S.n)
    (ht : S.Tight C x y)
    (hz : S.Sol z d) (pz : Periodic z S.n)
    (hm : S.mark z ∈ Icc (S.mark x) (S.mark y)) (i : ℤ) :
    dist (z i) (S.step i).ref < S.radius ∧ |d| < S.radius := by
  have hb := h.bound hx hz (fun _ => pz.sub px) hm.1 i
  rw [dist_comm, zero_sub, abs_neg] at hb
  have hb' := h.bound hz hy (fun _ => py.sub pz) hm.2 i
  have hb'' := hb.trans (show _ ≤ C * (S.step i).gauge (y i - x i) from by
    rw [← sub_add_sub_cancel (y i) (z i), map_add, mul_add]
    exact le_add_of_nonneg_left ((le_max_of_le_left dist_nonneg).trans hb'))
  obtain ⟨hl, hr⟩ := max_le_iff.mp hb''
  refine ⟨(dist_triangle _ (x i) _).trans_lt ?_, hr.trans_lt ?_⟩
  · rw [add_comm]
    exact lt_of_le_of_lt (add_le_add le_rfl hl) (ht i)
  · exact (le_add_of_nonneg_left dist_nonneg).trans_lt (ht i)

/- Convert the strip to finite-indexed data by taking the first
period, with cyclic successor. -/

lemma periodic_cast {α : Type*} {n : ℕ} [NeZero n] {f : ℤ → α} (h : Periodic f n)
    (i : ℤ) : f ((i : Fin n).val : ℤ) = f i := by
  have h' := h.int_mul (i / n) (i % n)
  rw [Int.cast_id, mul_comm, Int.emod_add_mul_ediv] at h'
  rw [Fin.val_intCast, Int.toNat_of_nonneg
    (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (NeZero.ne n)))]
  exact h'.symm

lemma cast_val {n : ℕ} [NeZero n] (i : Fin n) :
    ((i.val : ℤ) : Fin n) = i := by simp

variable (S)

local notation "XF" => ((Fin S.n → E) × ℝ)

def data [NeZero S.n] : Data (Fin S.n) E where
  next := Equiv.addRight 1
  F i := (S.step i.val).F
  gain i := (S.step i.val).gain
  contact i := (S.step i.val).contact
  drift i := (S.step (i + 1).val).drift
  read := 0
  gauge := (S.step 0).gauge
  s := (univ.pi fun i => Metric.closedBall (S.step i.val).ref S.radius)
    ×ˢ Metric.closedBall 0 S.radius

def tuple (x : ℤ → E) : XF := (fun i => x i.val, 0)

section
variable [NeZero S.n]

def spread (w : XF) (i : ℤ) := w.1 i

lemma periodic_spread (w : XF) : Periodic (S.spread w) S.n :=
  fun i => congrArg w.1 (by rw [Int.cast_add, Int.cast_natCast, Fin.natCast_self, add_zero])

@[simp] lemma spread_val (w : XF) (i : Fin S.n) : S.spread w i.val = w.1 i :=
  congrArg w.1 (cast_val _)

lemma mark_spread (w : XF) : S.mark (S.spread w) = S.data.mark w :=
  congrArg ((S.step 0).gauge ∘ w.1) Int.cast_zero

variable {S}

lemma Valid.tube_spread (h : S.Valid C) {w : XF} (hw : w ∈ S.data.s) (i : ℤ) :
    S.InTube i (S.spread w i) := by
  have hm : S.InTube (i : Fin S.n).val (S.spread w i) := hw.1 _ trivial
  rwa [InTube, periodic_cast h.period] at hm

lemma Valid.sol_spread (h : S.Valid C) {w : XF} (hw : S.data.Sol w) :
    S.Sol (S.spread w) w.2 := by
  refine ⟨h.tube_spread hw.mem, fun i => ?_⟩
  rw [← periodic_cast h.period i, ← periodic_cast h.period (i + 1),
    spread, spread, Int.cast_add, Int.cast_one]
  exact hw.step _

lemma Valid.linSol_spread (h : S.Valid C) {v w : XF} (hv : v ∈ S.data.s)
    (hw : S.data.LinearSol v w) : S.LinSol (S.spread v) (S.spread w) w.2 := by
  refine ⟨h.tube_spread hv, ?_, ?_, fun _ => S.periodic_spread _⟩
  · intro i
    rw [← periodic_cast h.period i, ← periodic_cast h.period (i + 1),
      spread, spread, spread, Int.cast_add, Int.cast_one]
    exact hw _
  · obtain ⟨R, hR⟩ := (finite_range fun i => ‖w.1 i‖).bddAbove
    exact ⟨R, fun i => hR (mem_range_self (i : Fin S.n))⟩

@[simp] lemma mark_tuple (x : ℤ → E) : S.data.mark (S.tuple x) = S.mark x := by
  simp [Data.mark, data, tuple, mark]

lemma periodic_next {α : Type*} {f : ℤ → α} (h : Periodic f S.n) (i : Fin S.n) :
    f (i + 1).val = f (i.val + 1) := by
  simpa only [Int.cast_add, cast_val, Int.cast_one] using periodic_cast h (i.val + 1)

lemma Valid.sol_tuple (h : S.Valid C) {x : ℤ → E} (hx : S.Sol x 0) (hp : Periodic x S.n) :
    S.data.Sol (S.tuple x) := by
  refine ⟨⟨fun i _ => hx.tube _, Metric.mem_closedBall_self h.radius_pos.le⟩, fun i => ?_⟩
  change (S.step i.val).F _ = x (i + 1).val + (0 : ℝ) • (S.step (i + 1).val).drift
  rw [periodic_next h.period, periodic_next hp]
  exact hx.step _

lemma Valid.data [FiniteDimensional ℝ E] (h : S.Valid C)
    {x y : ℤ → E}
    (hx : S.Sol x 0) (px : Periodic x S.n) (hy : S.Sol y 0) (py : Periodic y S.n)
    (ht : S.Tight C x y) (hlt : S.mark x < S.mark y) :
    S.data.Valid (S.tuple x) (S.tuple y) where
  compact := (isCompact_univ_pi fun _ => isCompact_closedBall ..).prod (isCompact_closedBall ..)
  regular w hw i := by
    change Border.Regular _ _ _ (S.step (i + 1).val).contact
      (S.step (i + 1).val).drift _
    rw [periodic_next h.period]
    exact h.regular _ _ (hw.1 i trivial)
  low := h.sol_tuple hx px
  high := h.sol_tuple hy py
  low_zero := rfl
  high_zero := rfl
  lt := by rwa [mark_tuple, mark_tuple]
  inside w hw hm := by
    rw [mark_tuple, mark_tuple, ← mark_spread] at hm
    have hi := h.strict hx px hy py ht (h.sol_spread hw) (S.periodic_spread _) hm
    simp only [Strip.data, interior_prod_eq, interior_pi_set finite_univ]
    constructor
    · intro i _
      apply Metric.ball_subset_interior_closedBall
      rw [← spread_val]
      exact (hi i.val).1
    · apply Metric.ball_subset_interior_closedBall
      rw [Metric.mem_ball, dist_zero_right]
      exact (hi 0).2
  uniq v w hv hw he := by
    obtain ⟨he, he'⟩ := h.uniq (h.sol_spread hv) (h.sol_spread hw)
      (fun _ => (S.periodic_spread _).sub (S.periodic_spread _))
      (by rwa [mark_spread, mark_spread])
    exact Prod.ext (funext fun i => by rw [← spread_val, he, spread_val]) he'
  mono v w hv hw hlt i := by
    simpa only [spread_val] using!
      (h.before (h.sol_spread hv) (h.sol_spread hw)
        (fun _ => (S.periodic_spread _).sub (S.periodic_spread _))
        (by rwa [mark_spread, mark_spread])).gain i.val
  kernel v w hv hw hzero := by
    obtain ⟨he, he'⟩ := h.lin_kernel (h.linSol_spread hv.mem hw) (by rwa [mark_spread])
    exact Prod.ext (funext fun i => by rw [← spread_val, he]; rfl) he'
  positive v w hv hw hpos i := by
    simpa only [spread_val] using!
      (h.lin_positive (h.linSol_spread hv.mem hw) (by rwa [mark_spread])).contact i.val

end

variable {S}

/-- Two tight periodic solutions (zero drift) have strictly ordered
total gains on opposite sides of 1. -/
public theorem Valid.gains [FiniteDimensional ℝ E] (h : S.Valid C)
    {x y : ℤ → E}
    (hx : S.Sol x 0) (px : Periodic x S.n) (hy : S.Sol y 0) (py : Periodic y S.n)
    (ht : S.Tight C x y) (hlt : S.mark x < S.mark y) :
    S.total x < 1 ∧ 1 < S.total y := by
  have : NeZero S.n := ⟨h.n_pos.ne'⟩
  simp only [total, ← Fin.prod_univ_eq_prod_range]
  exact (h.data hx px hy py ht hlt).gains

end Strip
end

/-!
# Cone estimates for a strip near frozen tangencies

* The main lemma concerns bounded entire solutions of
  `Aᵢ yᵢ = yᵢ₊₁ + d vᵢ₊₁`, for slowly varying data near the linearizations
  of tangencies (Xd2).
* Write `sᵢ = gaugeᵢ(yᵢ)` for the oriented center reading. A peak argument
  and frozen hyperbolicity off-center give `‖yᵢ‖ ≲ |sᵢ| + |d|`.
* For the border problem, `s` is periodic when `d ≠ 0`; deduce `d` is
  much smaller than `sᵢ` in that case. Then all center readings have
  the same sign, and (normalizing to 1) the direction shadows the frozen
  center at each step.
* Applying to solution differences and linearizations gives all the
  cone estimates of a valid strip.

All comparisons are in the absolute ultrapower (ordinary ultrafilter
compactness). In particular an internal solution can have a very large
bound, and a periodic strip can have a very large period; neither enters
the estimates.
-/

section
open scoped FilterAll
open Filter Topology Function Set Ultra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] public section

/-- Linear data at a seam, with the scalar test `B` for increasing gain.
The gauge is `a`. -/
structure Frame (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a : E →L[ℝ] ℝ
  v : E
  A : E →L[ℝ] E
  B : E →L[ℝ] ℝ

structure Frame.Hyper (f : Frame E) : Prop where
  pos : 0 < f.a f.v
  contact : ∀ u, f.a (f.A u) = f.a u
  side : ∀ u : ℤ → E, (∀ i, u (i+1) = f.A (u i)) →
    (∀ i, f.a (u i) = 0) → (∃ C, ∀ i, ‖u i‖ ≤ C) → u = 0
  center : ∃ u, f.a u = 1 ∧ f.A u = u ∧ 0 < f.B u

/-- A step is close to frozen linear data, within the tube. -/
structure Strip.NearFrame (S : Hy (Strip E)) (i : Hy ℤ) (f : Frame E) : Prop where
  gauge : Near (𝓝 f.a) (S.step i).gauge
  drift : Near (𝓝 f.v) (S.step i).drift
  transition : ∀ x : Hy E, Ev (S.InTube i x) →
    Near (𝓝 f.A) (fderiv ℝ (S.step i).F x)
  contact : ∀ x : Hy E, Ev (S.InTube i x) →
    Near (𝓝 f.a) ((S.step i).contact x)
  gain : ∀ x : Hy E, Ev (S.InTube i x) →
    Near (𝓝 f.B) (fderiv ℝ (S.step i).gain x)

structure Strip.Coherent (S : Hy (Strip E)) : Prop where
  count : Ev (0 < S.n)
  radius : Ev (0 < S.radius)
  period : Ev (Periodic S.step S.n)
  regular : Ev (∀ i x, S.InTube i x → S.Regular i x)
  frozen : ∀ i : Hy ℤ, ∃ f : Frame E, f.Hyper ∧
    ∀ k : ℤ, Strip.NearFrame S (i + k) f

end

/-! ## Linear cone lemma -/

structure Rail (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : ℤ → Frame E
  α : ℤ → E →L[ℝ] ℝ

namespace Rail
open scoped RealArith Ultra.Grow
variable (R : Rail E)

def s (y : ℤ → E) (i : ℤ) : ℝ := (R.f i).a (y i)

structure Run (y : ℤ → E) (d : ℝ) : Prop where
  step : ∀ i, (R.f i).A (y i) = y (i+1) + d • (R.f (i+1)).v
  bounded : ∃ C, ∀ i, ‖y i‖ ≤ C
  periodic : d ≠ 0 → ∃ n : ℕ, 0 < n ∧ Periodic (R.s y) n

/-- First bound, without dropping the forcing strength. -/
def Coercive (C : ℝ) : Prop :=
  ∀ y d, R.Run y d → ∀ i, ‖y i‖ ≤ C * (|R.s y i| + |d|)

structure Ray (C : ℝ) (y : ℤ → E) (d : ℝ) : Prop where
  pos : ∀ i, 0 < R.s y i
  bound : ∀ i, max (‖y i‖) |d| ≤ C * R.s y i
  contact : ∀ i, 0 < R.α i (y i)
  contact_bound : ∀ i, ‖y i‖ ≤ C * R.α i (y i)
  gain : ∀ i, 0 < (R.f i).B (y i)

structure Cone (C : ℝ) : Prop where
  kernel : ∀ y d, R.Run y d → R.s y 0 = 0 → y = 0 ∧ d = 0
  ray : ∀ y d, R.Run y d → 0 < R.s y 0 → R.Ray C y d

def slip (i : ℤ) : E →L[ℝ] ℝ :=
  (R.f (i+1)).a.comp (R.f i).A - (R.f i).a

def rate (i : ℤ) : ℝ := (R.f (i+1)).a (R.f (i+1)).v

lemma s_scale (c : ℝ) (y : ℤ → E) (i : ℤ) : R.s (c • y) i = c * R.s y i :=
  map_smul (R.f i).a _ _

lemma s_neg (y : ℤ → E) (i : ℤ) : R.s (-y) i = -R.s y i := map_neg (R.f i).a _

variable {R} {y : ℤ → E} {d C : ℝ}

lemma Run.scale (h : R.Run y d) (c : ℝ) : R.Run (c • y) (c * d) where
  step i := by rw [Pi.smul_apply, map_smul, h.step, smul_add, smul_smul, Pi.smul_apply]
  bounded := by
    obtain ⟨C, hC⟩ := h.bounded
    exact ⟨‖c‖ * C, fun i => (norm_smul c (y i)).trans_le
      (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _))⟩
  periodic hn := by
    obtain ⟨n, hp, he⟩ := h.periodic (right_ne_zero_of_mul hn)
    exact ⟨n, hp, fun i => by rw [s_scale, he i, s_scale]⟩

lemma Run.neg (h : R.Run y d) : R.Run (-y) (-d) := by
  simpa only [neg_one_smul, neg_one_mul] using h.scale (-1)

/-- Center increment equation. -/
lemma Run.incr (h : R.Run y d) (i : ℤ) :
    R.s y (i+1) - R.s y i = R.slip i (y i) - d * R.rate i := by
  simp only [slip, sub_apply, ContinuousLinearMap.comp_apply,
    h.step, map_add, map_smul, smul_eq_mul, s, rate]
  rarith

lemma Cone.mono (h : R.Cone C) {D : ℝ} (he : C ≤ D) : R.Cone D where
  kernel := h.kernel
  ray _ _ hy hp :=
    let a := h.ray _ _ hy hp
    { a with
      bound := fun i => (a.bound i).trans (mul_le_mul_of_nonneg_right he (a.pos i).le)
      contact_bound := fun i =>
        (a.contact_bound i).trans (mul_le_mul_of_nonneg_right he (a.contact i).le) }

/-! ### The peak argument

If coercivity fails for each standard constant, by overspill
it fails with constant `K²` where `K` tends sufficiently slowly
to infinity (so that even scaling the slip by `K` it tends to
zero). Package the peak by maximizing
`‖y‖ - K|s| - K²|d|` within factor 2, then rescale to unit
norm at the peak. Now `K s` has a finite limit there, which
propagates to each finite neighbor (small slip, and the barrier
`‖y‖ ≤ 3 + |K s|`). Extract a frozen bounded entire
orbit with vanishing center, necessarily zero, contradiction.
-/

structure Peak (R : Rail E) (K : ℝ) (y : ℤ → E) (d : ℝ) (i : ℤ) : Prop where
  run : R.Run y d
  force : K^2 * |d| ≤ 1
  barrier : ∀ j, ‖y j‖ ≤ 3 + |K * R.s y j|
  low : |K * R.s y i| ≤ 1
  unit : ‖y i‖ = 1

lemma peak {K : ℝ} (hK : 1 ≤ K) (h : ¬ R.Coercive (K^2)) :
    ∃ y d i, R.Peak K y d i := by
  unfold Coercive at h
  push Not at h
  obtain ⟨y, d, hy, i₀, hb⟩ := h
  let score i := ‖y i‖ - |K * R.s y i| - K^2 * |d|
  have hd := mul_nonneg (sq_nonneg K) (abs_nonneg d)
  have hs i : score i ≤ ‖y i‖ := (sub_le_self _ hd).trans (sub_le_self _ (abs_nonneg _))
  have hu : BddAbove (range score) :=
    let ⟨C, hC⟩ := hy.bounded
    ⟨C, by rintro _ ⟨i, rfl⟩; exact (hs i).trans (hC i)⟩
  have hp : 0 < ⨆ i, score i := by
    refine lt_of_lt_of_le ?_ (le_ciSup hu i₀)
    unfold score
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hK)]
    rarith [hb, (le_self_pow₀ hK two_ne_zero) * (abs_nonneg (R.s y i₀))]
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (half_lt_self hp)
  have hp := (half_pos hp).trans hi
  have hn := hp.trans_le (hs i)
  have hm j : ‖y j‖ - |K * R.s y j| - K^2 * |d| ≤ 2 * ‖y i‖ :=
    show score j ≤ _ by rarith [hi, le_ciSup hu j, hs i]
  dsimp only [score] at hp
  have hf : K^2 * |d| ≤ ‖y i‖ := by rarith [hp, abs_nonneg (K * R.s y i)]
  let c := ‖y i‖⁻¹
  have hc : 0 < c := inv_pos.mpr hn
  have he : c * ‖y i‖ = 1 := inv_mul_cancel₀ hn.ne'
  have ht j : |K * R.s (c • y) j| = c * |K * R.s y j| := by
    rw [s_scale, mul_left_comm, abs_mul, abs_of_pos hc]
  refine ⟨_, _, i, hy.scale c, ?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hc]
    rarith [hc * hf, he]
  · intro j
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc.le, ht]
    rarith [hc * hm j, hc * hf, he]
  · rw [ht]
    rarith [hc * hp, hc * hd, he]
  · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc.le, he]

/-! ### Frozen limits -/

local notation:50 x:51 " →ₛ " a:51 => Tendsto (fun [_i : UIdx] => x) uf (𝓝 a)

lemma limited {x : Hy ℝ} {a : ℝ} (h : x →ₛ a) : x ≲ 1 := by
  have : x - a ≺ 1 := near_zero_iff.mp (by simpa using! h.sub_const a)
  ugrow [this]

lemma clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Hy (E →L[ℝ] F)} {x : Hy E} {A₀ : E →L[ℝ] F} {x₀ : E}
    (hA : A →ₛ A₀) (hx : x →ₛ x₀) : A x →ₛ A₀ x₀ :=
  ((continuous_fst.clm_apply continuous_snd).tendsto (A₀, x₀)).comp (hA.prodMk_nhds hx)

structure Limit (R : Hy (Rail E)) (i : Hy ℤ) (f : Frame E) : Prop where
  hyper : f.Hyper
  A : ∀ k : ℤ, (R.f (i+k)).A →ₛ f.A
  B : ∀ k : ℤ, (R.f (i+k)).B →ₛ f.B
  a : ∀ k : ℤ, (R.f (i+k)).a →ₛ f.a
  α : ∀ k : ℤ, R.α (i+k) →ₛ f.a
  v : ∀ k : ℤ, (R.f (i+k)).v →ₛ f.v

def Frozen (R : Hy (Rail E)) : Prop := ∀ i : Hy ℤ, ∃ f, Limit R i f

section

variable {R : Hy (Rail E)} {i : Hy ℤ} {f : Frame E}

lemma Limit.at_a (h : Limit R i f) : (R.f i).a →ₛ f.a := by simpa using h.a 0

lemma Limit.rate (h : Limit R i f) : R.rate i →ₛ f.a f.v :=
  clm (h.a 1) (h.v 1)

lemma Frozen.slip (h : Frozen R) (i : Hy ℤ) : ‖R.slip i‖ ≺ 1 := by
  obtain ⟨f, hf⟩ := h i
  have hA : (R.f i).A →ₛ f.A := by simpa using hf.A 0
  have hc : (R.f (i+1)).a.comp (R.f i).A →ₛ f.a := by
    have he : f.a.comp f.A = f.a := ContinuousLinearMap.ext (hf.hyper.contact)
    nth_rw 1 [← he]
    exact ((continuous_fst.clm_comp continuous_snd).tendsto (f.a, f.A)).comp
      ((hf.a 1).prodMk_nhds hA)
  exact near_zero_iff.mp (by simpa only [sub_self, norm_zero] using! (hc.sub hf.at_a).norm)

lemma walk {p : ℤ → Prop} (h : p 0) (step : ∀ j, p j ↔ p (j+1)) (k : ℤ) : p k :=
  Int.inductionOn' k 0 h (fun j _ => (step j).mp)
    (fun j _ => by simpa only [sub_add_cancel] using (step (j-1)).mpr)

lemma lim_step {x y : Hy ℝ} {b : ℝ} (h : y - x ≺ 1 + |x|) :
    x →ₛ b ↔ y →ₛ b := by
  constructor
  · intro hx
    have hd : y - x →ₛ 0 := near_zero_iff.mpr (by ugrow [h, limited hx])
    simpa only [sub_add_cancel, zero_add] using hd.add hx
  · intro hy
    have hd : y - x →ₛ 0 := near_zero_iff.mpr (by ugrow [h, limited hy])
    simpa only [sub_sub_cancel, sub_zero] using hy.sub hd

variable {y : Hy (ℤ → E)} {d : Hy ℝ}

lemma incr_bound (hy : Ev (R.Run y d)) (j : Hy ℤ) :
    Ev (|R.s y (j+1) - R.s y j + d * R.rate j| ≤ ‖R.slip j‖ * ‖y j‖) := by
  exact filter_all _ => by
    rw [(¡hy).incr, sub_add_cancel]
    exact (R.slip j).le_opNorm _

/-- In peak analysis, the scaled center reading changes slowly, hence
its limits propagate both ways. Also used without scaling later on. -/
lemma Frozen.propagate (h : Frozen R)
    (hy : Ev (R.Run y d)) {K : Hy ℝ} (hd : K * d ≺ 1)
    (hs : ∀ j : Hy ℤ, K * ‖R.slip j‖ ≺ 1)
    (hb : ∀ j : Hy ℤ, ‖y j‖ ≲ 1 + |K * R.s y j|)
    {b : ℝ} (h₀ : K * R.s y i →ₛ b) (k : ℤ) :
    K * R.s y (i+k) →ₛ b := by
  have step (j : Hy ℤ) : K * R.s y j →ₛ b ↔ K * R.s y (j+1) →ₛ b := by
    obtain ⟨f, hf⟩ := h j
    have err : K * R.s y (j+1) - K * R.s y j ≺ 1 + |K * R.s y j| := by
      simp only [← mul_sub]
      ugrow [hd, hs j, hb j, limited hf.rate, incr_bound hy j]
    exact lim_step err
  refine walk (p := fun k => K * R.s y (i+k) →ₛ b)
    (by simpa only [add_zero] using h₀) ?_ k
  intro k
  simpa only [← add_assoc] using step (i+k)

lemma Limit.center_limit [FiniteDimensional ℝ E]
    (hf : Limit R i f) (hy : Ev (R.Run y d)) (hd : d ≺ 1)
    {b : ℝ} {c : E} (hc : f.a c = b) (ha : f.A c = c)
    (hs : ∀ k : ℤ, R.s y (i+k) →ₛ b)
    (hb : ∃ M : ℝ, ∀ k : ℤ, Ev (‖y (i+k)‖ ≤ M)) :
    y i →ₛ c := by
  obtain ⟨M, hM⟩ := hb
  have hex (k : ℤ) : ∃ u, ‖u‖ ≤ M ∧ y (i+k) →ₛ u := by
    obtain ⟨u, hu, hy⟩ := near_of_isCompact (x := y (i+k))
      (isCompact_closedBall 0 M) (by simpa using hM k)
    exact ⟨u, by simpa using hu, hy⟩
  choose u hb ht using hex
  have eq (k : ℤ) : u (k+1) = f.A (u k) := by
    have hd' : d →ₛ 0 := near_zero_iff.mpr hd
    apply tendsto_nhds_unique (ht (k+1))
    have hr := (clm (hf.A k) (ht k)).sub (hd'.smul (hf.v (k+1)))
    rw [zero_smul, sub_zero] at hr
    refine hr.congr' ?_
    filter_upwards [hy] with w hw
    rw [hw.step, ← add_assoc, add_sub_cancel_right]
  have hz (k : ℤ) : f.a (u k - c) = 0 := by
    have he : f.a (u k) = b := tendsto_nhds_unique (clm (hf.a k) (ht k)) (hs k)
    rw [map_sub, he, hc, sub_self]
  have hu := hf.hyper.side (fun k => u k - c)
    (fun k => by rw [eq, map_sub, ha]) hz
    ⟨M + ‖c‖, fun k => (norm_sub_le ..).trans (add_le_add_left (hb k) _)⟩
  have he : u 0 = c := sub_eq_zero.mp (congrFun hu 0)
  simpa only [add_zero, he] using ht 0

lemma Frozen.no_peak [FiniteDimensional ℝ E]
    (h : Frozen R) {K : Hy ℝ} (hK : 1 ≺ K)
    (herr : ∀ j : Hy ℤ, K * ‖R.slip j‖ ≺ 1)
    (hp : Ev (R.Peak K y d i)) : False := by
  obtain ⟨f, hf⟩ := h i
  have hd : K * d ≺ 1 := by ugrow [hK, hp.mono Peak.force]
  obtain ⟨b, _, h₀⟩ := near_of_isCompact (x := K * R.s y i)
    (isCompact_closedBall 0 1) (by simpa using hp.mono Peak.low)
  have hy := hp.mono Peak.run
  have hbar (j : Hy ℤ) : Ev (‖y j‖ ≤ 3 + |K * R.s y j|) :=
    hp.mono fun hp => hp.barrier _
  have ht := h.propagate hy hd herr (fun j => by ugrow [hbar j]) h₀.tendsto
  have hzero : y i →ₛ 0 := by
    refine hf.center_limit hy (by ugrow [hK, hd]) (map_zero _) (map_zero _) ?_ ?_
    · exact fun k => near_zero_iff.mpr (by ugrow [hK, limited (ht k)])
    · refine ⟨3 + (|b| + 1), fun k => ?_⟩
      have hlt := (ht k).abs.eventually (ge_mem_nhds (lt_add_one |b|))
      exact filter_all _ => (¡(hbar (i+k))).trans (add_le_add_right ¡hlt _)
  have he : (1 : ℝ) = ‖(0 : E)‖ :=
    tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hzero.norm
      (hp.mono fun hp => hp.unit.symm)
  exact one_ne_zero (he.trans (norm_zero))

lemma Frozen.coercive [FiniteDimensional ℝ E] (h : Frozen R) :
    ∃ C : ℝ, 1 ≤ C ∧ Ev (R.Coercive C) := by
  by_contra! hn
  let bad : Hy (ℝ → Prop) := fun k =>
    (∀ j, k^2 * ‖R.slip j‖ ≤ 1) ∧ ∃ y d i, R.Peak k y d i
  have hb (k : ℝ) (hk : 1 ≤ k) : Ev (bad k) := by
    have he := ev_not.mpr (hn _ (one_le_pow₀ hk (n := 2)))
    refine ev_and.mpr ⟨ev_forall.mpr (fun j => ?_), he.mono (peak hk)⟩
    ugrow [h.slip j]
  obtain ⟨n, ht, hbad⟩ := overspill (fun n => bad (↑n + 1))
    (fun n => hb _ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  let K : Hy ℝ := n + 1
  obtain ⟨herr, hp⟩ := ev_and.mp hbad
  have hK : 1 ≺ K := by
    rintro ⟨C, _, hc⟩
    obtain ⟨m, hm⟩ := exists_nat_gt C
    obtain ⟨i, h₁, h₂⟩ := (hc.and (near_atTop.mp ht m)).exists
    rw [abs_one, mul_one] at h₁
    exact hm.not_ge <| (Nat.cast_le.mpr h₂).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_of_abs_le h₁))
  obtain ⟨y, hp⟩ := ev_exists.mp hp
  obtain ⟨d, hp⟩ := ev_exists.mp hp
  obtain ⟨i, hp⟩ := ev_exists.mp hp
  refine h.no_peak hK (fun j => ?_) hp
  have herr : Ev (K^2 * ‖R.slip j‖ ≤ 1) := ev_forall.mp herr j
  ugrow [hK, herr]

end

/-! ### Dropping the forcing term -/

lemma Run.turn (h : R.Run y 1) (i : ℤ) :
    ∃ j, R.s y j ≤ R.s y i ∧ R.s y i ≤ R.s y (j+1) := by
  by_contra! hn
  obtain ⟨n, hp, he⟩ := h.periodic one_ne_zero
  have ha (k : ℕ) : R.s y (i + k.succ) < R.s y i := by
    induction k with
    | zero => rw [Nat.cast_one]; exact hn _ le_rfl
    | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact hn _ ih.le
  cases n with
  | zero => exact lt_irrefl _ hp
  | succ n => exact (ha n).ne (he i)

section

variable {R : Hy (Rail E)} {i : Hy ℤ} {y : Hy (ℤ → E)} {d : Hy ℝ}
variable (h : Frozen R) (hc : Ev (R.Coercive C))

include hc in
lemma limited_bound (hy : Ev (R.Run y d)) (j : Hy ℤ) :
    ‖y j‖ ≲ |R.s y j| + |d| := by
  have : Ev (‖y j‖ ≤ C * (|R.s y j| + |d|)) := filter_all _ => (¡hc) _ _ ¡hy _
  ugrow [this]

include h hc

lemma Frozen.no_turn (hy : Ev (R.Run y 1)) (hm : R.s y i ≲ 1) : False := by
  obtain ⟨j, ht⟩ := ev_exists.mp (hy.mono fun a => a.turn i)
  obtain ⟨f, hf⟩ := h j
  have hrate : Ev (f.a f.v / 2 ≤ R.rate j) :=
    hf.rate.eventually (le_mem_nhds (half_lt_self hf.hyper.pos))
  have hgap : Ev (0 ≤ R.s y (j+1) - R.s y j ∧
      |R.s y j| ≤ |R.s y i| + (R.s y (j+1) - R.s y j)) := by
    filter_upwards [ht] with w ht
    exact ⟨sub_nonneg.mpr (ht.1.trans ht.2), abs_le.mpr
      ⟨by rarith [ht.2, neg_le_abs (R.s y i)], by rarith [ht.1, ht.2, le_abs_self (R.s y i)]⟩⟩
  have hb : ‖y j‖ ≲ 1 + (R.s y (j+1) - R.s y j) := by
    ugrow [limited_bound hc hy j, hm, hgap]
  apply lt_irrefl (0 : ℝ)
  ugrow [hb, (hgap.mono And.left), hrate, half_pos hf.hyper.pos,
    h.slip j, incr_bound hy j]

lemma Frozen.small (hy : Ev (R.Run y d)) (hn : Ev (d ≠ 0)) (i : Hy ℤ) :
    d ≺ R.s y i := by
  intro hm
  have hh : Ev (R.Run (d⁻¹ • y) 1) :=
    filter_all _ => by simpa only [inv_mul_cancel₀ ¡hn] using (¡hy).scale d⁻¹
  apply h.no_turn hc hh (i := i)
  simp only [s_scale]
  ugrow [hm, hn]

lemma Frozen.force_bound : Ev (∀ y d, R.Run y d → ∀ i, |d| ≤ |R.s y i|) := by
  simp only [ev_forall, ev_imp]
  intro y d hy i
  by_cases hn : Ev (d = 0)
  · exact filter_all _ => by rw [¡hn, abs_zero]; exact abs_nonneg _
  · exact (h.small hc hy (ev_not.mpr hn) i).lt.mono le_of_lt

lemma Frozen.normalized [FiniteDimensional ℝ E] :
    Ev (∀ y d, R.Run y d → ∀ i, R.s y i = 1 →
      0 < R.s y (i+1) ∧ 1/2 < R.α i (y i) ∧ 0 < (R.f i).B (y i)) := by
  simp only [ev_forall, ev_imp]
  intro y d hy i hi
  have hd : d ≺ 1 := by
    by_cases hn : Ev (d = 0)
    · ugrow [hn]
    ugrow [h.small hc hy (ev_not.mpr hn) i, hi]
  have hs (k : ℤ) : R.s y (i+k) →ₛ 1 := by
    simpa only [one_mul] using h.propagate (i := i) hy (K := 1)
      (by simpa only [one_mul] using hd)
      (fun j => by simpa only [one_mul] using h.slip j)
      (fun j => by ugrow [limited_bound hc hy j, hd])
      (by simp only [one_mul]; exact tendsto_const_nhds.congr' (hi.mono Eq.symm)) k
  obtain ⟨f, hf⟩ := h i
  obtain ⟨u, hu, ha, hb⟩ := hf.hyper.center
  have ht : y i →ₛ u := by
    refine hf.center_limit hy hd hu ha hs ⟨C + 1, fun k => ?_⟩
    have hd' : d →ₛ 0 := near_zero_iff.mpr hd
    have hc' : C * (|R.s y (i+k)| + |d|) →ₛ C := by
      simpa only [abs_one, abs_zero, add_zero, mul_one] using
        (((hs k).abs.add hd'.abs).const_mul C)
    exact filter_all _ => ((¡hc) _ _ ¡hy _).trans
      ¡(hc'.eventually (ge_mem_nhds (lt_add_one C)))
  have hα : R.α i (y i) →ₛ 1 := hu ▸ clm (by simpa using hf.α 0) ht
  have hβ : (R.f i).B (y i) →ₛ f.B u := clm (by simpa using hf.B 0) ht
  exact ev_and.mpr ⟨(hs 1).eventually (lt_mem_nhds one_pos),
    ev_and.mpr ⟨hα.eventually (lt_mem_nhds (half_lt_self one_pos)),
      hβ.eventually (lt_mem_nhds hb)⟩⟩

end

/-- Restore arbitrary scaling and propagate sign, giving the cone property. -/
lemma cone_of_normalized (hC : 1 ≤ C) (hc : R.Coercive C)
    (hd : ∀ y d, R.Run y d → ∀ i, |d| ≤ |R.s y i|)
    (hn : ∀ y d, R.Run y d → ∀ i, R.s y i = 1 →
      0 < R.s y (i+1) ∧ 1/2 < R.α i (y i) ∧ 0 < (R.f i).B (y i)) :
    R.Cone (4*C) := by
  have pos {y d} (hy : R.Run y d) (i) (hp : 0 < R.s y i) :
      0 < R.s y (i+1) ∧ R.s y i / 2 < R.α i (y i) ∧ 0 < (R.f i).B (y i) := by
    have h := hn _ _ (hy.scale (R.s y i)⁻¹) i (by rw [s_scale, inv_mul_cancel₀ hp.ne'])
    rw [s_scale, Pi.smul_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      lt_inv_mul_iff₀ hp, mul_zero, lt_inv_mul_iff₀ hp,
      lt_inv_mul_iff₀ hp, mul_zero, mul_one_div] at h
    exact h
  have zero {y d} (hy : R.Run y d) (i) (hz : R.s y i = 0) :
      R.s y (i+1) = 0 ∧ y i = 0 ∧ d = 0 := by
    have he := hd _ _ hy i
    rw [hz, abs_zero, abs_nonpos_iff] at he
    have hz' := hc _ _ hy i
    rw [hz, he, abs_zero, add_zero, mul_zero, norm_le_zero_iff] at hz'
    refine ⟨?_, hz', he⟩
    simpa only [hz, hz', he, map_zero, sub_zero, zero_mul] using hy.incr i
  have sign {y d} (hy : R.Run y d) (i) : 0 < R.s y i ↔ 0 < R.s y 0 := by
    refine walk (p := fun j => 0 < R.s y j ↔ 0 < R.s y 0) Iff.rfl (fun j => ?_) i
    apply iff_congr _ Iff.rfl
    refine ⟨fun h => (pos hy j h).1, fun h => lt_of_not_ge fun hg => ?_⟩
    rcases hg.eq_or_lt with he|hlt
    · exact h.ne' (zero hy j he).1
    · have h' := (pos hy.neg j (by rwa [s_neg, neg_pos])).1
      rw [s_neg, neg_pos] at h'
      exact lt_asymm h h'
  constructor
  · intro y d hy hz
    refine ⟨funext fun i => (zero hy i ?_).2.1, (zero hy 0 hz).2.2⟩
    have hu := sign hy.neg i
    rw [s_neg, neg_pos, s_neg, neg_pos] at hu
    exact le_antisymm (le_of_not_gt ((sign hy i).not.mpr hz.le.not_gt))
      (le_of_not_gt (hu.not.mpr hz.ge.not_gt))
  · intro y d hy hp
    have hs i := (sign hy i).mpr hp
    have hi i := (pos hy i (hs i)).2
    have hd i : |d| ≤ R.s y i := (hd _ _ hy i).trans_eq (abs_of_pos (hs i))
    have hC' := zero_le_one.trans hC
    have hb i : ‖y i‖ ≤ 2 * C * R.s y i := by
      have h := hc _ _ hy i
      rw [abs_of_pos (hs i)] at h
      rarith [h, hC' * hd i]
    exact
      { pos := hs
        bound := fun i => max_le
          (by rarith [hb i, hC' * hs i])
          (by rarith [hd i, hC * hs i, hs i])
        contact := fun i => (half_pos (hs i)).trans (hi i).1
        contact_bound := fun i => by rarith [hb i, hC' * (hi i).1]
        gain := fun i => (hi i).2 }

/-- Cone estimates for all bounded runs. -/
lemma Frozen.cone [FiniteDimensional ℝ E] {R : Hy (Rail E)} (h : Frozen R) :
    ∃ C : ℝ, Ev (R.Cone C) := by
  obtain ⟨C, hC, hc⟩ := h.coercive
  exact ⟨4*C, filter_all _ =>
    cone_of_normalized hC ¡hc ¡(h.force_bound hc) ¡(h.normalized hc)⟩

end Rail

/-! ## Application to strips -/

namespace Strip

/-! ### Solution-dependent secant linearization -/

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def dual (u : E) : E →L[ℝ] ℝ := (exists_dual_vector'' ℝ u).choose

lemma dual_spec (u : E) : ‖dual u‖ ≤ 1 ∧ dual u u = ‖u‖ :=
  (exists_dual_vector'' ℝ u).choose_spec

/-- At equal points gives the linearization; at nearby points records the
difference as a linearized difference plus a rank-one correction. -/
def secant (f : E → F) (x y : E) :=
  fderiv ℝ f x + (dual (y-x)).smulRight
    (‖y-x‖⁻¹ • (f y - f x - fderiv ℝ f x (y-x)))

lemma secant_diag (f : E → F) (x : E) : secant f x x = fderiv ℝ f x := by
  ext
  simp [secant]

lemma secant_sub (f : E → F) (x y : E) :
    secant f x y (y-x) = f y - f x := by
  rcases eq_or_ne y x with rfl|hne
  · rw [sub_self, map_zero, sub_self]
  · rw [secant, add_apply, ContinuousLinearMap.smulRight_apply, (dual_spec _).2,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)), add_sub_cancel]

lemma secant_bound {s : Set E} (hs : Convex ℝ s) {f : E → F} {x y : E}
    (hx : x ∈ s) (hy : y ∈ s)
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z) {c : ℝ}
    (hc : ∀ z ∈ s, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ c) :
    ‖secant f x y - fderiv ℝ f x‖ ≤ c := by
  rcases eq_or_ne y x with rfl|hne
  · rw [secant_diag]; exact hc _ hx
  · rw [secant, add_sub_cancel_left, ContinuousLinearMap.norm_smulRight_apply]
    have h := hs.norm_image_sub_le_of_norm_fderiv_le' hf hc hx hy
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    refine (mul_le_of_le_one_left (norm_nonneg _) (dual_spec _).1).trans ?_
    rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_le_iff₀ hp, mul_comm]

lemma secant_near {s : Hy (Set E)} (hs : Ev (Convex ℝ s))
    {f : Hy (E → F)} {x y : Hy E} (hx : Ev (x ∈ s)) (hy : Ev (y ∈ s))
    (hf : Ev (∀ z ∈ s, DifferentiableAt ℝ f z))
    {L : E →L[ℝ] F}
    (hd : ∀ z : Hy E, Ev (z ∈ s) → Near (𝓝 L) (fderiv ℝ f z)) :
    Near (𝓝 L) (secant f x y) := by
  have hz : Near (𝓝 0) (secant f x y - fderiv ℝ f x) := by
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    have hb : Ev (∀ z ∈ s, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ ε/2) := by
      simp only [ev_forall, ev_imp]
      intro z hz
      have h := ((hd z hz).tendsto.sub (hd x hx).tendsto).norm
      rw [sub_self, norm_zero] at h
      exact h.eventually (ge_mem_nhds (half_pos hε))
    simp only [dist_zero_right]
    exact filter_all _ => (secant_bound ¡hs ¡hx ¡hy ¡hf ¡hb).trans_lt (half_lt_self hε)
  simpa only [sub_add_cancel, zero_add] using! hz.tendsto.add (hd x hx).tendsto

end

variable (S : Strip E)

def rail (x y : ℤ → E) : Rail E where
  f i :=
    { a := (S.step i).gauge
      v := (S.step i).drift
      A := secant (S.step i).F (x i) (y i)
      B := secant (S.step i).gain (x i) (y i) }
  α i := (S.step i).contact (y i)

def Inside (x : ℤ → E) : Prop := ∀ i, S.InTube i (x i)

lemma convex_tube (i : ℤ) : Convex ℝ {x | S.InTube i x} :=
  convex_closedBall _ _

variable {S}

lemma Coherent.frozen_rail {S : Hy (Strip E)} (h : Coherent S)
    {x y : Hy (ℤ → E)} (hx : Ev (S.Inside x)) (hy : Ev (S.Inside y)) :
    Rail.Frozen (S.rail x y) := by
  intro i
  obtain ⟨f, hf, hh⟩ := h.frozen i
  have px (j : Hy ℤ) : Ev (S.InTube j (x j)) := hx.mono fun h => h j
  have py (j : Hy ℤ) : Ev (S.InTube j (y j)) := hy.mono fun h => h j
  have cv (j : Hy ℤ) : Ev (Convex ℝ {z | S.InTube j z}) :=
    .of_forall (fun [_i : UIdx] => S.convex_tube _)
  refine ⟨f, ?_⟩
  exact {
    hyper := hf
    a k := (hh k).gauge
    α k := (hh k).contact _ (py _)
    v k := (hh k).drift
    A k := secant_near (f := (S.step (i+k)).F) (cv _) (px _) (py _)
      (h.regular.mono fun h z hz => (h _ z hz).cd.differentiableAt one_ne_zero)
      (hh k).transition
    B k := secant_near (f := (S.step (i+k)).gain) (cv _) (px _) (py _)
      (h.regular.mono fun h z hz => (h _ z hz).gain_cd.differentiableAt one_ne_zero)
      (hh k).gain }

structure Good (S : Strip E) (C : ℝ) : Prop where
  count : 0 < S.n
  radius : 0 < S.radius
  pos : 0 < C
  period : Periodic S.step S.n
  regular : ∀ i x, S.InTube i x → S.Regular i x
  cone : ∀ x y, S.Inside x → S.Inside y → (S.rail x y).Cone C

lemma Coherent.good [FiniteDimensional ℝ E] {S : Hy (Strip E)}
    (h : Coherent S) : ∃ C : ℝ, 0 < C ∧ Ev (S.Good C) := by
  let p : Hy (ℕ → (ℤ → E) × (ℤ → E) → Prop) := fun n z =>
    S.Inside z.1 ∧ S.Inside z.2 → (S.rail z.1 z.2).Cone (n+1)
  have hs (z : Hy ((ℤ → E) × (ℤ → E))) : ∃ n : ℕ, Ev (p n z) := by
    by_cases hz : Ev (S.Inside z.1 ∧ S.Inside z.2)
    · obtain ⟨hx, hy⟩ := ev_and.mp hz
      obtain ⟨C, hc⟩ := (h.frozen_rail hx hy).cone
      exact ⟨⌈C⌉₊, hc.mono fun hc _ => hc.mono ((Nat.le_ceil _).trans (lt_add_one _).le)⟩
    exact ⟨0, ev_imp.mpr (fun ha => (hz ha).elim)⟩
  obtain ⟨n, hn⟩ := uniformize p (.of_forall
    (fun _ _ _ hle hm he => (hm he).mono (by gcongr))) hs
  have hp : (0 : ℝ) < n + 1 := by positivity
  exact ⟨_, hp, filter_all _ => ⟨¡h.count, ¡h.radius, hp, ¡h.period, ¡h.regular,
    fun x y hx hy => (¡hn) (x,y) ⟨hx,hy⟩⟩⟩

variable {C : ℝ} {x y z : ℤ → E} {d e : ℝ}

namespace Good
variable (h : S.Good C)
include h

lemma periodic (hp : Periodic z S.n) :
    ∃ n : ℕ, 0 < n ∧ Periodic ((S.rail x y).s z) n := by
  refine ⟨S.n, h.count, fun i => ?_⟩
  change (S.step _).gauge (z _) = _
  rw [h.period i, hp i]
  rfl

lemma run (hx : S.Sol x d) (hy : S.Sol y e)
    (hp : d ≠ e → Periodic (y - x) S.n) : (S.rail x y).Run (y - x) (e - d) where
  periodic hn := h.periodic (hp (sub_ne_zero.mp hn).symm)
  bounded := by
    refine ⟨S.radius + S.radius, fun i => ?_⟩
    rw [Pi.sub_apply, ←dist_eq_norm]
    exact (dist_triangle_right ..).trans (add_le_add (hy.tube i) (hx.tube i))
  step i := by
    change secant _ _ _ (y i - x i) = y (i+1) - x (i+1) + _ • (S.step _).drift
    rw [secant_sub, hx.step, hy.step, sub_smul]
    abel

lemma before (hx : S.Sol x d) (hy : S.Sol y e)
    (hp : d ≠ e → Periodic (y - x) S.n) (hlt : S.mark x < S.mark y) :
    S.Before C x y d e := by
  have hpos : 0 < (S.rail x y).s (y - x) 0 :=
    show 0 < (S.step 0).gauge (y 0 - x 0) by rw [map_sub]; exact sub_pos.mpr hlt
  have r := (h.cone _ _ hx.tube hy.tube).ray _ _ (h.run hx hy hp) hpos
  exact {
    lt i := by rw [←sub_pos, ←map_sub]; exact r.pos i
    bound i := by rw [abs_sub_comm, dist_comm, dist_eq_norm]; exact r.bound i
    contact i := by rw [dist_comm, dist_eq_norm]; exact r.contact_bound i
    gain i := by rw [←sub_pos, ←secant_sub]; exact r.gain i }

lemma lin_run (hy : S.LinSol x y e) : (S.rail x x).Run y e where
  bounded := hy.bounded
  periodic hn := h.periodic (hy.periodic hn)
  step i := by
    change secant _ _ _ _ = _
    rw [secant_diag]
    exact hy.step i

lemma positive (hx : S.Inside x) (hy : (S.rail x x).Run y e)
    (hp : 0 < S.mark y) : S.Positive x y := by
  have r := (h.cone _ _ hx hx).ray _ _ hy hp
  exact ⟨hp, r.contact, fun i => by rw [← secant_diag]; exact r.gain i⟩

lemma valid : S.Valid C where
  n_pos := h.count
  radius_pos := h.radius
  pos := h.pos
  period := h.period
  regular := h.regular
  order x y d e hx hy hp := by
    rcases lt_trichotomy (S.mark x) (S.mark y) with hl|he|hl
    · exact .inr (.inl (h.before hx hy hp hl))
    · have hz : (S.step 0).gauge (y 0 - x 0) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr he.symm
      obtain ⟨hx, hd⟩ := (h.cone _ _ hx.tube hy.tube).kernel _ _ (h.run hx hy hp) hz
      exact .inl ⟨(sub_eq_zero.mp hx).symm, (sub_eq_zero.mp hd).symm⟩
    · refine .inr (.inr (h.before hy hx (fun hn => ?_) hl))
      rw [← neg_sub]
      exact fun i => congrArg Neg.neg (hp hn.symm i)
  linear x y e hy := by
    rcases lt_trichotomy 0 (S.mark y) with hp|he|hn
    · exact .inr (.inl (h.positive hy.tube (h.lin_run hy) hp))
    · exact .inl ((h.cone _ _ hy.tube hy.tube).kernel _ _ (h.lin_run hy) he.symm)
    · exact .inr (.inr (h.positive hy.tube (h.lin_run hy).neg (by rwa [mark_neg, neg_pos])))

end Good

public theorem Coherent.valid [FiniteDimensional ℝ E] {S : Hy (Strip E)} (h : Coherent S) :
    ∃ C : ℝ, 0 < C ∧ Ev (S.Valid C) :=
  let ⟨_, hp, hg⟩ := h.good; ⟨_, hp, hg.mono Good.valid⟩

end Strip
end

/-!
# Reading pin statuses on a valid strip

The cone estimates give order on the two-way trapped set, and any two-root
case is a strict splitting by the cyclic gain comparison. For a neutral orbit
the linear cone estimates alone give the saddle sign. This is the finite,
individual-geometry part of the wrap argument (Xd2); the compactness
argument is separate.

`Lift` describes following actual trapping in strip coordinates. The seams can
use different momentum corrections. It is the strip maps, *not* necessarily
these changes of coordinates, which have good derivative estimates.
-/

open Bichar Filter Function Set Topology

variable {g : Met} {P : ℝ} {K : Set (V 3)} {C : ℝ} {S : Strip Phase} {x y : Phase}

@[expose] public section

namespace Loop

abbrev ret (g : Met) (P : ℝ) (x : Phase) := pRay g 0 x P
abbrev mu (g : Met) (P : ℝ) (x : Phase) := mult g 0 x P
abbrev traps (g : Met) (K : Set (V 3)) := {x | Trapped g K x}

end Loop
open Loop

/-- Strip coordinates `phase` and cumulative gain `mass`, based on actual
initial data. `down` changes back to actual coordinates on seam zero. -/
structure Lift where
  phase : Phase → ℤ → Phase
  mass : ℤ → Phase → ℝ
  down : Phase → Phase

namespace Lift

abbrev Y (L : Lift) (i : ℤ) (x : Phase) := L.phase x i

/-- Lift identities for a trapped point, including identities in its germ
to get the linearized dynamics. -/
structure GoodAt (L : Lift) (S : Strip Phase) (g : Met) (P : ℝ) (x : Phase) : Prop where
  tube : ∀ i, S.InTube i (L.Y i x)
  ret_diff : DifferentiableAt ℝ (ret g P) x
  mu_diff : DifferentiableAt ℝ (mu g P) x
  phase_diff : ∀ i, DifferentiableAt ℝ (L.Y i) x
  mass_diff : ∀ i, DifferentiableAt ℝ (L.mass i) x
  down_diff : DifferentiableAt ℝ L.down (L.Y S.n x)
  down_left : L.down (L.Y 0 x) = x
  down_full : ret g P =ᶠ[𝓝 x] L.down ∘ L.Y S.n
  fst : (Prod.fst ∘ L.Y 0) =ᶠ[𝓝 x] Prod.fst
  phase_step : ∀ i, (S.step i).F ∘ L.Y i =ᶠ[𝓝 x] L.Y (i+1)
  mass_step : ∀ i, L.mass (i+1) =ᶠ[𝓝 x]
    fun z => (S.step i).gain (L.Y i z) * L.mass i z
  phase_shift : ∀ i, L.Y (i+S.n) =ᶠ[𝓝 x] L.Y i ∘ ret g P
  mass_full : L.mass 0 ∘ ret g P =ᶠ[𝓝 x] fun z => L.mass S.n z * mu g P z
  mass_pos : ∀ i, 0 < L.mass i x
  mu_pos : 0 < mu g P x
  contact : ∃ r ∈ Ioc (0 : ℝ) 2, ∀ v,
    (S.step 0).contact (L.Y 0 x) v = r * -taut x v

structure LoopOK (L : Lift) (S : Strip Phase) (g : Met) (P : ℝ) (K : Set (V 3)) (C : ℝ) :
    Prop where
  valid : S.Valid C
  compact : IsCompact (traps g K)
  maps : MapsTo (ret g P) (traps g K) (traps g K)
  surj : SurjOn (ret g P) (traps g K) (traps g K)
  enclosed : ∀ x, Trapped g K x → Trapped g (interior K) x
  pairing : ∀ x, Root g P K x → ∀ v,
    taut x (phaseD (pRay g) 0 x P v) = mu g P x * taut x v
  good {x : Phase} : Trapped g K x → L.GoodAt S g P x
  tight : ∀ x y, Trapped g K x → Trapped g K y → S.Tight C (L.phase x) (L.phase y)

end Lift
end

open Loop
namespace Lift

variable {L : Lift}

lemma GoodAt.sol (h : L.GoodAt S g P x) : S.Sol (L.phase x) 0 where
  tube := h.tube
  step i := by rw [zero_smul, add_zero]; exact (h.phase_step i).eq_of_nhds

lemma GoodAt.periodic (h : L.GoodAt S g P x) (hf : ret g P x = x) :
    Periodic (L.phase x) S.n := fun i =>
  (h.phase_shift i).eq_of_nhds.trans (congrArg (L.Y i) hf)

lemma GoodAt.full (h : L.GoodAt S g P x) : L.Y 0 (ret g P x) = L.Y S.n x := by
  simpa only [zero_add] using! (h.phase_shift 0).symm.eq_of_nhds

lemma GoodAt.pos (h : L.GoodAt S g P x) : (L.Y 0 x).1 = x.1 := h.fst.eq_of_nhds

lemma GoodAt.total (h : L.GoodAt S g P x) (hf : ret g P x = x) :
    S.total (L.phase x) * mu g P x = 1 := by
  have hh (k : ℕ) :
      (∏ j ∈ Finset.range k, (S.step j).gain (L.phase x j)) * L.mass 0 x =
      L.mass k x := by
    induction k with
    | zero => simp only [Finset.prod_range_zero, Nat.cast_zero, one_mul]
    | succ k ih =>
      rw [Finset.prod_range_succ, mul_comm _ ((S.step k).gain _), mul_assoc, ih,
        Nat.cast_succ]
      exact (h.mass_step k).symm.eq_of_nhds
  apply mul_right_cancel₀ (h.mass_pos 0).ne'
  rw [mul_right_comm, Strip.total, hh, one_mul]
  exact h.mass_full.symm.eq_of_nhds.trans (congrArg (L.mass 0) hf)

/-! ## Ordering trapped data -/

def key (L : Lift) (S : Strip Phase) (x : Phase) := S.mark (L.phase x)

lemma key_def : L.key S x = (S.step 0).gauge (L.Y 0 x) := rfl

namespace LoopOK

variable (h : L.LoopOK S g P K C)
include h

lemma cont_key : ContinuousOn (L.key S) (traps g K) :=
  fun _ hx => ((S.step 0).gauge.continuous.continuousAt.comp
    ((h.good hx).phase_diff 0).continuousAt).continuousWithinAt

lemma inj_key : InjOn (L.key S) (traps g K) := by
  intro x hx y hy he
  obtain ⟨he, _⟩ := h.valid.uniq (h.good hx).sol (h.good hy).sol
    (fun hn => (hn rfl).elim) he
  exact (h.good hx).down_left.symm.trans
    ((congrArg L.down (congrFun he 0)).trans (h.good hy).down_left)

lemma before (hx : Trapped g K x) (hy : Trapped g K y)
    (hlt : L.key S x < L.key S y) : S.Before C (L.phase x) (L.phase y) 0 0 :=
  h.valid.before (h.good hx).sol (h.good hy).sol (fun hn => (hn rfl).elim) hlt

lemma mono (hx : Trapped g K x) (hy : Trapped g K y)
    (hle : L.key S x ≤ L.key S y) :
    L.key S (ret g P x) ≤ L.key S (ret g P y) := by
  rcases hle.eq_or_lt with he|hlt
  · exact le_of_eq (congrArg _ (congrArg _ (h.inj_key hx hy he)))
  · rw [key_def, key_def, (h.good hx).full, (h.good hy).full,
      ← (show S.step S.n = S.step 0 by simpa only [zero_add] using h.valid.period 0)]
    exact ((h.before hx hy hlt).lt _).le

lemma min_root (hne : (traps g K).Nonempty) :
    ∃ x, Root g P K x ∧ IsMinOn (L.key S) (traps g K) x := by
  obtain ⟨x, hx, hm⟩ := h.compact.exists_isMinOn hne h.cont_key
  refine ⟨x, ⟨hx, h.inj_key (h.maps hx) hx (le_antisymm ?_ (hm (h.maps hx)))⟩, hm⟩
  obtain ⟨y, hy, rfl⟩ := h.surj hx
  exact h.mono hx hy (hm hy)

lemma max_root (hne : (traps g K).Nonempty) :
    ∃ x, Root g P K x ∧ IsMaxOn (L.key S) (traps g K) x := by
  obtain ⟨x, hx, hm⟩ := h.compact.exists_isMaxOn hne h.cont_key
  refine ⟨x, ⟨hx, h.inj_key (h.maps hx) hx (le_antisymm (hm (h.maps hx)) ?_)⟩, hm⟩
  obtain ⟨y, hy, rfl⟩ := h.surj hx
  exact h.mono hy hx (hm hy)

lemma multipliers (hx : Root g P K x) (hy : Root g P K y)
    (hlt : L.key S x < L.key S y) : 1 < mu g P x ∧ mu g P y < 1 := by
  have a := h.good hx.toTrapped
  have b := h.good hy.toTrapped
  obtain ⟨hl, hr⟩ := h.valid.gains a.sol (a.periodic hx.fixed) b.sol (b.periodic hy.fixed)
    (h.tight _ _ hx.toTrapped hy.toTrapped) hlt
  constructor
  · simpa only [a.total hx.fixed, one_mul] using mul_lt_mul_of_pos_right hl a.mu_pos
  · simpa only [b.total hy.fixed, one_mul] using mul_lt_mul_of_pos_right hr b.mu_pos

lemma max_up (hx : Up g P K x) (hz : Trapped g K y) : L.key S y ≤ L.key S x := by
  obtain ⟨w, hw, hm⟩ := h.max_root ⟨x, hx.toTrapped⟩
  exact le_trans (hm hz) <| le_of_not_gt fun hlt =>
    hx.le.not_gt (h.multipliers hx.toRoot hw hlt).1

lemma uniq_up (hx : Up g P K x) (hy : Up g P K y) : x = y :=
  h.inj_key hx.toTrapped hy.toTrapped
    (le_antisymm (h.max_up hy hx.toTrapped) (h.max_up hx hy.toTrapped))

lemma uniq_neutral (hx : Up g P K x) (he : mu g P x = 1)
    (hy : Trapped g K y) : y = x := by
  obtain ⟨w, hw, hm⟩ := h.min_root ⟨y, hy⟩
  refine h.inj_key hy hx.toTrapped (le_antisymm (h.max_up hx hy) (le_trans ?_ (hm hy)))
  exact le_of_not_gt fun hlt => (h.multipliers hw hx.toRoot hlt).2.ne he

public lemma exists_root (hne : ∃ x, Trapped g K x) : ∃ x, Root g P K x :=
  (h.max_root hne).imp fun _ => And.left

public lemma order (hx : Up g P K x) (hy : Trapped g K y) :
    dist x.1 y.1 ≤ (C * 2) * taut x (y - x) := by
  rcases (h.max_up hx hy).eq_or_lt with he|hlt
  · cases h.inj_key hy hx.toTrapped he
    rw [dist_self, sub_self, taut, Prod.fst_zero, dotProduct_zero, mul_zero]
  · have ax := h.good hx.toTrapped
    have ay := h.good hy
    obtain ⟨r, hr, hα⟩ := ax.contact
    have hb : dist x.1 y.1 ≤ C * r * taut x (y - x) := calc
      _ ≤ dist (L.Y 0 y) (L.Y 0 x) := by
        rw [← ax.pos, ← ay.pos, dist_comm]
        exact le_max_left _ _
      _ ≤ C * (S.step 0).contact (L.Y 0 x) (L.Y 0 x - L.Y 0 y) :=
        (h.before hy hx.toTrapped hlt).contact 0
      _ = _ := by
        rw [hα, taut, taut, Prod.fst_sub, Prod.fst_sub, ax.pos, ay.pos,
          ←dotProduct_neg, neg_sub, mul_assoc]
    have hn := nonneg_of_mul_nonneg_right (dist_nonneg.trans hb) (mul_pos h.valid.pos hr.1)
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr.2 h.valid.pos.le) hn)

end LoopOK

/-! ## Linearized dynamics -/

abbrev liftVec (L : Lift) (x v : Phase) (i : ℤ) := fderiv ℝ (L.Y i) x v

namespace GoodAt

variable (a : L.GoodAt S g P x)
include a

lemma down_der (v : Phase) : phaseD (pRay g) 0 x P v =
    fderiv ℝ L.down (L.Y S.n x) (L.liftVec x v S.n) := by
  change fderiv ℝ (ret g P) x v = _
  rw [a.down_full.fderiv_eq, fderiv_comp x a.down_diff (a.phase_diff _)]
  rfl

lemma fst_vec (v : Phase) : (L.liftVec x v 0).1 = v.1 := by
  have he := (a.phase_diff 0).hasFDerivAt.fst
  have h' := he.congr_of_eventuallyEq a.fst.symm
  exact DFunLike.congr_fun (h'.unique (ContinuousLinearMap.fst ℝ (V 3) (V 3)).hasFDerivAt) v

lemma shift_vec (hf : ret g P x = x) (v : Phase) (i : ℤ) :
    L.liftVec x v (i + S.n) = L.liftVec x (phaseD (pRay g) 0 x P v) i := by
  have hi : DifferentiableAt ℝ (L.Y i) (ret g P x) := hf.symm ▸ a.phase_diff _
  rw [liftVec, (a.phase_shift i).fderiv_eq, fderiv_comp x hi a.ret_diff, hf]
  rfl

variable (h : S.Valid C) (hf : ret g P x = x) {u : ℤ → Phase}
  (hu : ∀ q, u (q+1) = phaseD (pRay g) 0 x P (u q))
  (hb : ∃ R, ∀ q, ‖u q‖ ≤ R)
include hf hu

lemma slide (i q : ℤ) : L.liftVec x (u 0) i = L.liftVec x (u q) (i - S.n * q) := by
  have hp : Periodic (fun r => L.liftVec x (u r) (i - S.n * r)) 1 := by
    intro r
    dsimp only
    rw [hu, ← a.shift_vec hf, mul_add, mul_one, ← sub_sub, sub_add_cancel]
  simpa only [Int.cast_id, id_eq, mul_one, zero_add, mul_zero, sub_zero] using
    (hp.int_mul q 0).symm

include h hb

lemma linear : S.LinSol (L.phase x) (L.liftVec x (u 0)) 0 where
  tube := a.tube
  step i := by
    have hd := (h.regular i _ (a.tube i)).cd.differentiableAt one_ne_zero
    rw [zero_smul, add_zero]
    refine Eq.symm ?_
    rw [liftVec, ← (a.phase_step i).fderiv_eq, fderiv_comp x hd (a.phase_diff i)]
    rfl
  periodic := fun hn => (hn rfl).elim
  bounded := by
    have hn : 0 < (S.n : ℤ) := Int.natCast_pos.mpr h.n_pos
    obtain ⟨R, hR⟩ := hb
    obtain ⟨B, hB⟩ := ((finite_Ico (0 : ℤ) S.n).image
      (fun i => ‖fderiv ℝ (L.Y i) x‖ * R)).bddAbove
    refine ⟨B, fun i => ?_⟩
    rw [a.slide hf hu i (i / S.n), ←Int.emod_def]
    refine ((fderiv ℝ _ _).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hR _) (norm_nonneg _)).trans ?_)
    exact hB ⟨_, ⟨Int.emod_nonneg i hn.ne', Int.emod_lt_of_pos i hn⟩, rfl⟩

lemma kernel (hz : taut x (u 0) = 0) : u = 0 := by
  obtain ⟨r, _, hα⟩ := a.contact
  have he : (S.step 0).contact (L.Y 0 x) (L.liftVec x (u 0) 0) = 0 := by
    rw [hα, taut, a.fst_vec, ←taut, hz, neg_zero, mul_zero]
  have hy : L.liftVec x (u 0) = 0 := by
    rcases h.linear _ _ _ (a.linear h hf hu hb) with ⟨hy, _⟩ | hp | hp
    · exact hy
    · exact absurd he (hp.contact 0).ne'
    · exact absurd ((map_neg ..).trans (by rw [he, neg_zero])) (hp.contact 0).ne'
  funext q
  obtain ⟨q, rfl⟩ : ∃ p, q = p + 1 := ⟨q-1, (sub_add_cancel ..).symm⟩
  have hh := a.slide hf hu (S.n + S.n * q) q
  rw [hy, add_sub_cancel_right] at hh
  rw [hu, a.down_der, ←hh, Pi.zero_apply, map_zero, Pi.zero_apply]

omit hu hb

lemma positive {v : Phase} (hv : phaseD (pRay g) 0 x P v = v) (hp : taut x v < 0) :
    S.Positive (L.phase x) (L.liftVec x v) := by
  obtain ⟨r, hr, hα⟩ := a.contact
  have he : 0 < (S.step 0).contact (L.Y 0 x) (L.liftVec x v 0) := by
    rw [hα, taut, a.fst_vec]
    exact mul_pos hr.1 (neg_pos.mpr hp)
  have hl : S.LinSol (L.phase x) (L.liftVec x v) 0 :=
    a.linear h hf (u := fun _ => v) (fun _ => hv.symm) ⟨_, fun _ => le_refl _⟩
  rcases h.linear _ _ _ hl with ⟨hy, _⟩ | hh | hh
  · rw [hy, Pi.zero_apply, map_zero] at he
    exact (lt_irrefl _ he).elim
  · exact hh
  · have h' := hh.contact 0
    rw [Pi.neg_apply, map_neg, neg_pos] at h'
    exact (lt_asymm he h').elim

end GoodAt

/-! ### Saddle sign by differentiating the gain product -/

def ld (x v : Phase) (f : Phase → ℝ) := fderiv ℝ f x v / f x

lemma ld_mul {v : Phase} {f g k : Phase → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (pf : 0 < f x) (pg : 0 < g x) (he : k =ᶠ[𝓝 x] fun z => f z * g z) :
    ld x v k = ld x v f + ld x v g := by
  have hd : fderiv ℝ k x v = f x * fderiv ℝ g x v + g x * fderiv ℝ f x v := by
    rw [he.fderiv_eq, fderiv_fun_mul hf hg]; rfl
  rw [ld, ld, ld, hd, he.eq_of_nhds]
  field_simp
  ring

lemma ld_comp {v : Phase} {f : Phase → ℝ} {g : Phase → Phase}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) :
    ld x v (f ∘ g) = ld (g x) (fderiv ℝ g x v) f := by
  rw [ld, ld, fderiv_comp x hf hg]
  rfl

lemma GoodAt.sign (a : L.GoodAt S g P x) (h : S.Valid C) (hf : ret g P x = x)
    {v : Phase} (hv : phaseD (pRay g) 0 x P v = v) (hp : taut x v < 0) :
    fderiv ℝ (mu g P) x v < 0 := by
  have hm : StrictMono (fun i => ld x v (L.mass i)) := by
    refine strictMono_int_of_lt_succ fun i => ?_
    have r := h.regular i _ (a.tube i)
    have d := r.gain_cd.differentiableAt one_ne_zero
    have dd : DifferentiableAt ℝ ((S.step i).gain ∘ L.Y i) x :=
      d.comp x (a.phase_diff i)
    rw [ld_mul dd (a.mass_diff i) r.gain_pos (a.mass_pos i) (a.mass_step i),
      ld_comp d (a.phase_diff i)]
    exact lt_add_of_pos_left _ (div_pos ((a.positive h hf hv hp).gain i) r.gain_pos)
  change fderiv ℝ (ret g P) x v = v at hv
  have he := ld_mul (v := v) (a.mass_diff _) a.mu_diff (a.mass_pos _) a.mu_pos a.mass_full
  rw [ld_comp (hf.symm ▸ a.mass_diff _) a.ret_diff, hv, hf] at he
  have hn := hm (Int.natCast_pos.mpr h.n_pos)
  dsimp only at hn
  rw [he] at hn
  have hn : ld x v (mu g P) < 0 := (add_lt_iff_neg_left _).mp hn
  rw [ld, div_lt_iff₀ a.mu_pos, zero_mul] at hn
  exact hn

lemma exists_fixed (A : Phase →L[ℝ] Phase) (hx : rad x.2 = 1)
    (hinv : ∀ v, taut x (A v) = taut x v) :
    ∃ v, A v = v ∧ v ≠ 0 := by
  by_contra! h
  let B := A.toLinearMap - LinearMap.id
  have hs : Surjective B :=
    LinearMap.injective_iff_surjective.mp <| (injective_iff_map_eq_zero B).mpr
      fun v hv => h v (sub_eq_zero.mp hv)
  obtain ⟨v, hv⟩ := hs (x.2, 0)
  change A v - v = _ at hv
  exact one_ne_zero' ℝ <| calc
    1 = taut x (x.2, 0) := (rad_eq_one.mp hx).symm
    _ = taut x (A v) - taut x v := by
      rw [← hv, taut, Prod.fst_sub, dotProduct_sub]; rfl
    _ = 0 := sub_eq_zero.mpr (hinv v)

namespace LoopOK
variable (h : L.LoopOK S g P K C)
include h

public lemma hyper (hx : Root g P K x) : HyperSide g P x :=
  fun _ hu hz hb => (h.good hx.toTrapped).kernel h.valid hx.fixed hu hb (hz 0)

lemma kernel (hx : Root g P K x) {v : Phase}
    (hv : phaseD (pRay g) 0 x P v = v) (hz : taut x v = 0) : v = 0 :=
  congrFun (h.hyper hx (fun _ => v) (fun _ => hv.symm) (fun _ => hz)
    ⟨_, fun _ => le_refl _⟩) 0

lemma center (hx : Root g P K x) (he : mu g P x = 1) :
    ∃ v, Center g P x v := by
  obtain ⟨v, hv, hn⟩ := exists_fixed (phaseD (pRay g) 0 x P) hx.unit fun w =>
    by rw [h.pairing _ hx, he, one_mul]
  have hz : taut x v ≠ 0 := fun hz => hn (h.kernel hx hv hz)
  let u := (-1 / taut x v) • v
  have hp : taut x u = -1 := by
    rw [taut, show u.1 = _ from Prod.smul_fst .., dotProduct_smul]
    exact div_mul_cancel₀ _ hz
  have hu : phaseD (pRay g) 0 x P u = u := by unfold u; rw [map_smul, hv]
  refine ⟨u, hp, hu, (h.good hx.toTrapped).sign h.valid hx.fixed hu ?_⟩
  exact hp.trans_lt (neg_neg_of_pos one_pos)

public lemma crossing : Crossing g P K := by
  by_cases hc : ∃ x, Up g P K x
  · obtain ⟨x, hx⟩ := hc
    rcases hx.le.lt_or_eq with hlt|he
    · refine .inr (.inl ⟨x, hx, h.enclosed _ hx.toTrapped, hlt, ?_,
        fun _ hy => h.uniq_up hy hx⟩)
      intro v hv
      apply h.kernel hx.toRoot hv
      have hh := h.pairing _ hx.toRoot v
      rw [hv] at hh
      by_contra hn
      exact hlt.ne <| mul_right_cancel₀ hn <| by rw [one_mul]; exact hh.symm
    · exact .inr (.inr ⟨x, hx, h.enclosed _ hx.toTrapped, he, h.hyper hx.toRoot,
        h.center hx.toRoot he, fun _ => h.uniq_neutral hx he⟩)
  · exact .inl hc

end LoopOK
end Lift

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Border
