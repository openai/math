module

public import Mathlib.Analysis.Normed.Group.Real

/-!
# Uniformity via filters

For families of objects controlled by ball predicates (e.g., Sobolev balls),
`OK` and `Good` express big-O and boundedness along filters. This lets a proof of
uniform estimates reason about one family at a time, without bookkeeping of
constants. To extract uniform constants one can use the principal filter of
all inputs, or (e.g., in perturbative estimates) the filter of inputs at
vanishing scale: see `from_tendsto` below.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

open Filter Topology

variable {ι κ α β γ : Type*}

/-- Big-O along a filter, for a given ball predicate. -/
def OK (ball : α → ℝ → Prop) (l : Filter ι) (f : ι → α) (d : ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ball (f i) (C * d i)

/-- Bounded along a filter. -/
abbrev Good (ball : α → ℝ → Prop) (l : Filter ι) (f : ι → α) : Prop :=
  OK ball l f (fun _ => 1)

/-- A basic interface for ball predicates. -/
class BallLike (ball : α → ℝ → Prop) : Prop where
  mono {x : α} {r s : ℝ} : ball x r → r ≤ s → ball x s
  nonneg {x : α} {r : ℝ} : ball x r → 0 ≤ r

class AddBallLike [AddCommGroup α] (ball : α → ℝ → Prop) : Prop extends BallLike ball where
  zero : ball 0 0
  add {x y : α} {r s : ℝ} : ball x r → ball y s → ball (x + y) (r + s)
  neg {x : α} {r : ℝ} : ball x r → ball (-x) r

def NormBall [Norm α] (x : α) (r : ℝ) : Prop := ‖x‖ ≤ r

instance [SeminormedAddCommGroup α] : AddBallLike (@NormBall α _) where
  mono := le_trans
  nonneg := le_trans (norm_nonneg _)
  zero := le_of_eq (norm_zero)
  add hx hy := (norm_add_le ..).trans (add_le_add hx hy)
  neg hx := le_trans (norm_neg _).le hx

variable {A : α → ℝ → Prop} {B : β → ℝ → Prop} {D : γ → ℝ → Prop}
  {l : Filter ι} {f f' : ι → α} {g : ι → β} {u : ι → γ} {d e : ι → ℝ} {C : ℝ}

/-- Unpack boundedness with a positive bound. -/
theorem good_iff : Good A l f ↔ ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, A (f i) C := by
  simp only [Good, OK, mul_one]

namespace OK

theorem bound (hf : Good A l f) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, A (f i) C :=
  good_iff.mp hf

theorem of_bound [BallLike A] (h : ∀ᶠ i in l, A (f i) C) : Good A l f :=
  good_iff.mpr ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..),
    h.mono fun _ hi => BallLike.mono hi (le_max_left ..)⟩

theorem of_eventually (h : ∀ᶠ i in l, A (f i) (d i)) : OK A l f d :=
  ⟨1, zero_lt_one, by simpa only [one_mul] using h⟩

theorem nonneg [BallLike A] (hf : OK A l f d) : ∀ᶠ i in l, 0 ≤ d i := by
  obtain ⟨_, hc, hf⟩ := hf
  exact hf.mono fun _ hi => (mul_nonneg_iff_of_pos_left hc).mp (BallLike.nonneg hi)

theorem mono_mul [BallLike A] (hf : OK A l f d) (hC : 0 < C)
    (h : ∀ᶠ i in l, d i ≤ C * e i) : OK A l f e := by
  obtain ⟨c, hc, hf⟩ := hf
  refine ⟨c * C, mul_pos hc hC, ?_⟩
  filter_upwards [hf, h] with i hi hie
  rw [mul_assoc]
  exact BallLike.mono hi (mul_le_mul_of_nonneg_left hie hc.le)

theorem mono [BallLike A] (hf : OK A l f d) (h : ∀ᶠ i in l, d i ≤ e i) : OK A l f e :=
  hf.mono_mul zero_lt_one (by simpa only [one_mul] using h)

theorem trans [BallLike A] (hf : OK A l f d) (h : OK NormBall l d e) : OK A l f e := by
  obtain ⟨_, hc, h⟩ := h
  exact hf.mono_mul hc (h.mono fun _ hi => le_trans (Real.le_norm_self _) hi)

theorem filter_mono {l' : Filter ι} (hf : OK A l f d) (h : l' ≤ l) : OK A l' f d := by
  obtain ⟨c, hc, hf⟩ := hf
  exact ⟨c, hc, h hf⟩

theorem comp {k : Filter κ} {j : κ → ι} (hf : OK A l f d) (h : Tendsto j k l) :
    OK A k (fun i => f (j i)) (fun i => d (j i)) := by
  obtain ⟨c, hc, hf⟩ := hf
  exact ⟨c, hc, h.eventually hf⟩

theorem congr (hf : OK A l f d) (h : ∀ᶠ i in l, f i = f' i) : OK A l f' d := by
  obtain ⟨c, hc, hf⟩ := hf
  refine ⟨c, hc, ?_⟩
  filter_upwards [hf, h] with i hi heq
  rwa [← heq]

theorem imp (hf : OK A l f d) (h : ∀ᶠ i in l, ∀ r, A (f i) r → B (g i) r) :
    OK B l g d := by
  obtain ⟨c, hc, hf⟩ := hf
  exact ⟨c, hc, (h.and hf).mono fun _ hi => hi.1 _ hi.2⟩

theorem imp_mul (hf : OK A l f d) (hC : 0 < C)
    (h : ∀ᶠ i in l, ∀ r, A (f i) r → B (g i) (C * r)) : OK B l g d := by
  obtain ⟨c, hc, hf⟩ := hf
  refine ⟨C * c, mul_pos hC hc, ?_⟩
  filter_upwards [hf, h] with i hi hi'
  rw [mul_assoc]
  exact hi' _ hi

/-- Every sufficiently large constant works. Useful for simultaneous bounds. -/
theorem large [BallLike A] (hf : OK A l f d) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ i in l, A (f i) (C * d i) := by
  have hd := hf.nonneg
  obtain ⟨c, _, hf⟩ := hf
  filter_upwards [eventually_ge_atTop c] with C hC
  filter_upwards [hf, hd] with i hi hid
  exact BallLike.mono hi (mul_le_mul_of_nonneg_right hC hid)

theorem bound₂ [BallLike A] [BallLike B] (hf : OK A l f d) (hg : OK B l g e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, A (f i) (C * d i) ∧ B (g i) (C * e i) := by
  obtain ⟨C, hC, hf', hg'⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hf.large.and hg.large)).exists
  exact ⟨C, hC, hf'.and hg'⟩

theorem imp₂ [BallLike A] [BallLike B] (hf : OK A l f d) (hg : OK B l g d)
    (h : ∀ᶠ i in l, ∀ r, A (f i) r → B (g i) r → D (u i) r) : OK D l u d := by
  obtain ⟨c, hc, h'⟩ := hf.bound₂ hg
  exact ⟨c, hc, (h.and h').mono fun _ hi => hi.1 _ hi.2.1 hi.2.2⟩

theorem imp₂_mul [BallLike A] [BallLike B] (hf : OK A l f d) (hg : OK B l g d)
    (hC : 0 < C) (h : ∀ᶠ i in l, ∀ r, A (f i) r → B (g i) r → D (u i) (C * r)) :
    OK D l u d := by
  obtain ⟨c, hc, h'⟩ := hf.bound₂ hg
  refine ⟨C * c, mul_pos hC hc, ?_⟩
  filter_upwards [h, h'] with i hi hi'
  rw [mul_assoc]
  exact hi _ hi'.1 hi'.2

theorem imp_prod (hf : OK A l f d) (hg : OK B l g e) (hC : 0 < C)
    (h : ∀ᶠ i in l, ∀ r s, A (f i) r → B (g i) s → D (u i) (C * r * s)) :
    OK D l u (fun i => d i * e i) := by
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨s, hs, hg⟩ := hg
  refine ⟨C * r * s, mul_pos (mul_pos hC hr) hs, ?_⟩
  filter_upwards [h, hf, hg] with i hi hfi hgi
  rw [mul_mul_mul_comm, mul_assoc C r]
  exact hi _ _ hfi hgi

theorem good [BallLike A] (hf : OK A l f d) (hd : Tendsto d l (𝓝 0)) : Good A l f :=
  hf.mono (hd.eventually (ge_mem_nhds zero_lt_one))

theorem small [BallLike A] (hf : OK A l f d) (hd : Tendsto d l (𝓝 0)) (hC : 0 < C) :
    ∀ᶠ i in l, A (f i) C := by
  obtain ⟨r, hr, hf⟩ := hf
  filter_upwards [hf, hd.eventually (ge_mem_nhds (div_pos hC hr))] with i hi hid
  exact BallLike.mono hi ((le_div_iff₀' hr).mp hid)

theorem tendsto_zero [SeminormedAddCommGroup α] (hf : OK NormBall l f d)
    (hd : Tendsto d l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  apply Metric.nhds_basis_closedBall.tendsto_right_iff.mpr
  intro ε hε
  simpa only [NormBall, Metric.mem_closedBall, dist_zero_right] using hf.small hd hε

section

variable [AddCommGroup α] [AddBallLike A]

theorem zero (hd : ∀ᶠ i in l, 0 ≤ d i) : OK A l (fun _ => 0) d :=
  of_eventually (hd.mono fun _ hi => BallLike.mono AddBallLike.zero hi)

theorem good_zero : Good A l (fun _ => 0) :=
  zero (Eventually.of_forall fun _ => zero_le_one)

theorem neg (hf : OK A l f d) : OK A l (fun i => -f i) d :=
  hf.imp (Eventually.of_forall fun _ _ => AddBallLike.neg)

theorem add (hf : OK A l f d) (hf' : OK A l f' d) : OK A l (fun i => f i + f' i) d :=
  hf.imp₂_mul hf' zero_lt_two (Eventually.of_forall fun _ _ h h' => by
    rw [two_mul]; exact AddBallLike.add h h')

theorem sub (hf : OK A l f d) (hf' : OK A l f' d) : OK A l (fun i => f i - f' i) d := by
  simp only [sub_eq_add_neg]
  exact hf.add hf'.neg

theorem sum {F : ι → κ → α} {s : Finset κ} (hd : ∀ᶠ i in l, 0 ≤ d i)
    (h : ∀ j ∈ s, OK A l (fun i => F i j) d) : OK A l (fun i => ∑ j ∈ s, F i j) d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero hd
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

end
end OK

/-- Extract constants (`c`) uniform at sufficiently small scales (`d`).
`ι` should index *all* possible inputs; `P` is the input precondition,
`Q` the desired conclusion, `R` a side condition on the constants (like positivity).

E.g., for a perturbative estimate the inputs could be the initial data and the
claimed scale `d`; `P` is "the data lie in an H^m ball of radius `d`"; and `Q`
could be "there exists a solution satisfying a bound `c * d`". This lemma supports
proving it by working with families throughout (filter-wise), so the proof need
not track `δ` or `c` explicitly.
-/
theorem from_tendsto (d : ι → ℝ) (P : ι → Prop) (R : α → Prop) (Q : ι → α → Prop)
    (h : ∀ l : Filter ι, Tendsto d l (𝓝 0) → (∀ᶠ i in l, P i) →
      ∃ c, R c ∧ ∀ᶠ i in l, Q i c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ c, R c ∧ ∀ i, P i → |d i| ≤ δ → Q i c := by
  let l := comap d (𝓝 0) ⊓ 𝓟 {i | P i}
  have hd : Tendsto d l (𝓝 0) := map_le_iff_le_comap.mpr inf_le_left
  have hP : ∀ᶠ i in l, P i := eventually_inf_principal.mpr
    (Eventually.of_forall fun _ hi => hi)
  obtain ⟨c, hc, hQ⟩ := h l hd hP
  obtain ⟨δ, hδ, hQ'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (eventually_comap.mp (eventually_inf_principal.mp hQ))
  refine ⟨δ, hδ, c, hc, fun i hi hdi => hQ' ?_ i rfl hi⟩
  simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hdi

/-- Uniformize in an additional input `j` preserving filter-wise control. -/
theorem uniformize_OK (P : ι → κ → Prop) (u : ι → κ → α)
    (h : ∀ k : Filter (ι × κ), Tendsto Prod.fst k l → (∀ᶠ ij in k, P ij.1 ij.2) →
      OK A k (fun ij => u ij.1 ij.2) (fun ij => d ij.1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ j, P i j → A (u i j) (C * d i) := by
  let k : Filter (ι × κ) := comap Prod.fst l ⊓ 𝓟 {ij | P ij.1 ij.2}
  have hk : Tendsto Prod.fst k l := map_le_iff_le_comap.mpr inf_le_left
  have hP : ∀ᶠ ij in k, P ij.1 ij.2 := eventually_inf_principal.mpr
    (Eventually.of_forall fun _ hi => hi)
  obtain ⟨C, hC, hb⟩ := h k hk hP
  refine ⟨C, hC, ?_⟩
  exact (eventually_comap.mp (eventually_inf_principal.mp hb)).mono
    fun i hi j => hi (i, j) rfl

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
