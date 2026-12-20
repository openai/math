module

public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Order.Filter.Curry
import Mathlib.Analysis.Calculus.MeanValue

public section

open Filter Set Topology

namespace OAI.NumberTheory.BSD.C10.Var

variable {α β : Type*}

@[expose]
def AtMost (f : α → ℝ) (l : Filter α) (a : ℝ) : Prop :=
  ∀ ⦃r : ℝ⦄, a < r → ∀ᶠ i in l, f i < r

variable {l : Filter α} {f g : α → ℝ} {a b : ℝ}

namespace AtMost

theorem mono_left (h : AtMost g l a) (hle : f ≤ᶠ[l] g) :
    AtMost f l a :=
  fun _ hr => (hle.and (h hr)).mono fun _ hx => hx.1.trans_lt hx.2

theorem congr (h : AtMost f l a) (he : f =ᶠ[l] g) :
    AtMost g l a := h.mono_left he.symm.le

theorem mono (h : AtMost f l a) (hle : a ≤ b) :
    AtMost f l b :=
  fun _ hr => h (hle.trans_lt hr)

theorem of_le (h : ∀ᶠ i in l, f i ≤ a) : AtMost f l a :=
  fun _ hr => h.mono fun _ hi => hi.trans_lt hr

theorem const (a : ℝ) : AtMost (fun _ => a) l a :=
  of_le (Eventually.of_forall fun _ => le_rfl)

theorem of_eps (h : ∀ ε > 0, AtMost f l (a + ε)) : AtMost f l a := by
  intro r hr
  obtain ⟨ε,hε,hε'⟩ := exists_between (sub_pos.mpr hr)
  exact h ε hε (lt_sub_iff_add_lt'.mp hε')

theorem of_tendsto (h : Tendsto f l (𝓝 a)) : AtMost f l a :=
  fun _ hr => h.eventually (gt_mem_nhds hr)

theorem le [NeBot l] (h : AtMost f l a) (hf : Tendsto f l (𝓝 b)) : b ≤ a := by
  by_contra! hba
  obtain ⟨_,hr,hr'⟩ := exists_between hba
  exact hr'.not_ge (le_of_tendsto hf ((h hr).mono fun _ hi => hi.le))

theorem tendsto (h : AtMost f l a) (h' : AtMost (fun i => -f i) l (-a)) :
    Tendsto f l (𝓝 a) :=
  tendsto_order.2 ⟨fun _ hr => (h' (neg_lt_neg hr)).mono fun _ hi => neg_lt_neg_iff.mp hi,
    fun _ hr => h hr⟩

theorem add (h : AtMost f l a) (k : AtMost g l b) :
    AtMost (fun i => f i + g i) l (a + b) := by
  intro r hr
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_sub_iff_add_lt.mpr hr)
  filter_upwards [h hs, k (lt_sub_comm.mp hs')] with i hf hg
  exact (add_lt_add hf hg).trans_eq (add_sub_cancel ..)

theorem mul_const (h : AtMost f l a) {c : ℝ} (hc : 0 ≤ c) :
    AtMost (fun i => f i * c) l (a * c) := by
  rcases hc.eq_or_lt with (rfl|hc)
  · simp only [mul_zero]
    exact const 0
  exact fun _ hr => (h ((lt_div_iff₀ hc).mpr hr)).mono fun _ hi => (lt_div_iff₀ hc).mp hi

theorem const_mul (h : AtMost f l a) {c : ℝ} (hc : 0 ≤ c) :
    AtMost (fun i => c * f i) l (c * a) := by
  simpa only [mul_comm c] using h.mul_const hc

theorem sub (h : AtMost f l a) (k : Tendsto g l (𝓝 b)) :
    AtMost (fun i => f i - g i) l (a - b) := by
  simpa only [sub_eq_add_neg] using h.add (of_tendsto k.neg)

theorem sum {s : Finset β} {f : β → α → ℝ} {a : β → ℝ}
    (h : ∀ j ∈ s, AtMost (f j) l (a j)) :
    AtMost (fun i => ∑ j ∈ s, f j i) l (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem curry {m : Filter β} {F : α × β → ℝ}
    (h : AtMost f l a) (k : ∀ᶠ i in l, AtMost (fun j => F (i,j)) m (f i)) :
    AtMost F (l.curry m) a :=
  fun _ hr => (k.and (h hr)).mono fun _ hi => hi.1 hi.2

end AtMost

theorem curry_neBot (l : Filter α) (m : Filter β) [NeBot l] [NeBot m] :
    NeBot (l.curry m) := by
  refine ⟨fun h => ?_⟩
  have : ∀ᶠ _ in l.curry m, False := by rw [h]; exact eventually_bot
  exact (eventually_curry_iff.mp this).exists.choose_spec.exists.choose_spec

theorem tendsto_curry {X : Type*} [TopologicalSpace X]
    {f : α → X} {a : X} {m : Filter β} {F : α × β → X}
    (h : Tendsto f l (𝓝 a)) (k : ∀ᶠ i in l, Tendsto (fun j => F (i,j)) m (𝓝 (f i))) :
    Tendsto F (l.curry m) (𝓝 a) :=
  fun _ hs => (k.and (h.eventually (eventually_eventually_nhds.2 hs))).mono fun _ hi => hi.1 hi.2

/-- From a Dini bound to a secant bound. -/
theorem secant_le {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {F : X → ℝ} {x v : X} {t : ℝ}
    (ht : 0 < t) (hc : ContinuousOn (fun s : ℝ => F (x + s • v)) (Icc 0 t))
    (hd : ∀ s ∈ Icc 0 t, AtMost
      (fun u => (F (x + s • v + u • v) - F (x + s • v)) / u)
        (𝓝[>] 0) a) :
    (F (x + t • v) - F x) / t ≤ a := by
  rw [div_le_iff₀ ht, sub_le_iff_le_add]
  refine image_le_of_liminf_slope_right_le_deriv_boundary (B := fun s => a*s + F x)
    (B' := fun _ => a) hc (by simp) (by fun_prop) (fun s _ => ?_) ?_ (right_mem_Icc.mpr ht.le)
  · apply HasDerivAt.hasDerivWithinAt
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul a).add_const (F x)
  · intro s hs r hr
    have h : Tendsto (fun z => z - s) (𝓝[>] s) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun z => z) (𝓝[>] s) (𝓝 s) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using this.sub_const s
      · exact eventually_mem_nhdsWithin.mono fun z hz => (sub_pos.mpr (show s < z from hz))
    refine ((h.eventually (hd s (Ico_subset_Icc_self hs) hr)).mono fun z hz => ?_).frequently
    simpa only [slope_def_field, add_assoc, ← add_smul, add_sub_cancel] using hz

end OAI.NumberTheory.BSD.C10.Var
