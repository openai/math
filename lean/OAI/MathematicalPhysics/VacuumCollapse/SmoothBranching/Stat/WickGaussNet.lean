module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic

/-!
# High probability on nets

This file deals with asserting estimates simultaneously throughout large
families, with high probability. Especially for uniform readout bounds
([V] D7 and elsewhere).

The `gauss` filter from `Wick.Defs` directly supports events that are
expressed via **external predicates**. However, when using a union bound one
usually has to look inside the estimates, to uniformize constants, etc.

We give:

* `gaussNet`: high probability, simultaneously on any given "net"
  of allowed log-cardinality. Once a claim has been established in this
  filter, it can easily be reparameterized, combined with others, and
  applied on specific nets. This works even if all the claims are external.
* A **domination theorem**, `gaussNet.rank`, to establish such claims in
  the first place. Essentially, given any internal way to score results,
  the pair of parameter and noise in this filter scores as well as the
  same parameter with some noise in any high probability event you specify
  (even an event chosen depending on the pair).
* Consequences, e.g., if an internal family `f x g` is for some parameter
  `x` bounded with high probability, in the sense of an external estimate
  like `≲ₛ`, then that bound will hold, simultaneously for each such `x`
  in the net.

Importantly, all of this can be used **on top of** uniformly scoring on
a completely unbounded family of other parameters. For instance, Wick
evaluation bounds over an entire batch with an open mask estimate.

Example usage, with net variable of type `Z`, adaptive parameter in `Y`:
```
variable [Freq]

example (f : Family (Z → (K → ℝ) → Y → ℝ))
    (s : Family (Finset Z)) (hs : NetSize D s)
    (h : ∀ z : Family Z, ∀ᶠ g : Family (K → ℝ) in gauss K D,
      ∀ y : Family Y, f z g y ≲ₛ 1) :
    ∀ᶠ g : Family (K → ℝ) in gauss K D,
      ∀ z : Family Z, Ev (z ∈ s) → ∀ y : Family Y, f z g y ≲ₛ 1 := by
  have hnet : ∀ᶠ p in gaussNet K D Z, ∀ y : Family Y, f p.1 p.2 y ≲ₛ 1 := by
    filter_upwards [gaussNet.of_bound_adaptive D f] with p hp
    exact hp (h p.1)
  exact gaussNet.all hs hnet
```
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Ultra

variable {K : Hy Type} [∀ [UIdx], Fintype K] {D : Hy ℝ} {X Y Z : Hy Type*}

/-! ## Size of nets -/

/-- Allowed size of a net for parameter `D`. -/
def NetSize (D : Hy ℝ) (s : Family (Finset X)) : Prop :=
  Real.log (1 + s.card) ≲ max 1 D

namespace NetSize
open scoped Ultra.Grow

variable {s : Family (Finset X)} {t : Family (Finset Y)}

private theorem one_add_pos (n : ℕ) : (0 : ℝ) < 1 + n :=
  add_pos_of_pos_of_nonneg one_pos (Nat.cast_nonneg _)

private theorem log_nonneg (n : ℕ) : 0 ≤ Real.log (1 + n) :=
  Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem bound (h : NetSize D s) : Real.log (1 + s.card) ≲ max 1 D := h

theorem singleton (D : Hy ℝ) (x : Family X) : NetSize D ({x}) := by
  simp only [NetSize, Finset.card_singleton]
  exact (Bound.const _).trans (Bound.of_le
    (.of_forall zero_le_one) (.of_forall (le_max_left ..)))

theorem of_card_le (h : NetSize D s) (le : Ev (t.card ≤ s.card)) : NetSize D t :=
  Bound.trans
    (Bound.of_le (.of_forall (log_nonneg _))
      (le.mono fun h => Real.log_le_log (one_add_pos _)
        (add_le_add le_rfl (Nat.cast_le.mpr h))))
    h.bound

theorem image [∀ [UIdx], DecidableEq Y] (h : NetSize D s) (f : Family (X → Y)) :
    NetSize D (s.image f) :=
  h.of_card_le (.of_forall Finset.card_image_le)

private theorem log_product (n m : ℕ) :
    Real.log (1 + (n * m : ℕ)) ≤ Real.log (1 + n) + Real.log (1 + m) := by
  rw [← Real.log_mul (one_add_pos _).ne' (one_add_pos _).ne']
  apply Real.log_le_log (one_add_pos _)
  rw [Nat.cast_mul, add_mul, mul_add (n : ℝ), one_mul, mul_one]
  exact add_le_add (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem product (h : NetSize D s) (h' : NetSize D t) : NetSize D (s ×ˢ t) :=
  Bound.trans
    (Bound.of_le (.of_forall (log_nonneg _))
      (.of_forall (by intro i; rw [Finset.card_product]; apply log_product)))
    (h.bound.add h'.bound)

theorem exp_bound (h : NetSize D s) :
    ∃ n : ℕ, Ev (s.card ≤ Real.exp (n * max 1 D)) := by
  obtain ⟨C, _, h⟩ := h.bound
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨n, ?_⟩
  filter_upwards [h] with i hi
  have hp : 0 ≤ max 1 D := zero_le_one.trans (le_max_left ..)
  refine le_trans (le_add_of_nonneg_left zero_le_one)
    ((Real.log_le_iff_le_exp (one_add_pos _)).mp ?_)
  rw [abs_of_nonneg hp] at hi
  exact (le_abs_self _).trans (hi.trans (mul_le_mul_of_nonneg_right hn.le hp))

/-- Polynomial size is allowed if `D` is at least logarithmic. -/
theorem of_poly [Freq] (hD : Real.log Freq.N ≲ max 1 D)
    (h : Nat.cast s.card ≲[poly] 1) : NetSize D s := by
  obtain ⟨n, hn⟩ := bound_poly_iff.mp
    (show 1 + (s.card : ℝ) ≲[poly] 1 by ugrow [h])
  refine Bound.trans ?_ hD
  apply Bound.of_at n
  filter_upwards [Freq.huge.one_lt, hn] with i hi hn
  rw [abs_of_nonneg (log_nonneg _), abs_of_nonneg (Real.log_nonneg hi.le), ← Real.log_pow]
  rw [abs_one, mul_one] at hn
  exact Real.log_le_log (one_add_pos _) ((le_abs_self _).trans hn)

end NetSize

/-! ## Joint filter -/

/-- High probability, simultaneously for the elements of any given net of allowed size. -/
def gaussNet (K : Hy Type) [∀ [UIdx], Fintype K] (D : Hy ℝ) (X : Hy Type*) :
    Filter (Family X × Family (K → ℝ)) where
  sets := {B | ∀ s : Family (Finset X), NetSize D s →
    ∀ᶠ g : Family (K → ℝ) in gauss K D, ∀ x : Family X, Ev (x ∈ s) → (@x, @g) ∈ B}
  univ_sets := fun _ _ => Eventually.of_forall fun _ _ _ => Set.mem_univ _
  sets_of_superset := fun h sub s hs => (h s hs).mono fun _ hg x hx => sub (hg x hx)
  inter_sets := fun h h' s hs =>
    ((h s hs).and (h' s hs)).mono fun _ hg x hx => ⟨hg.1 x hx, hg.2 x hx⟩

theorem eventually_gaussNet {B : Family X × Family (K → ℝ) → Prop} :
    (∀ᶠ p in gaussNet K D X, B p) ↔
    ∀ s : Family (Finset X), NetSize D s →
      ∀ᶠ g : Family (K → ℝ) in gauss K D, ∀ x : Family X, Ev (x ∈ s) → B (x, g) := Iff.rfl

namespace gaussNet

/-- Realize on all of a net. -/
theorem all {s : Family (Finset X)} (hs : NetSize D s)
    {B : Family X × Family (K → ℝ) → Prop} (h : ∀ᶠ p in gaussNet K D X, B p) :
    ∀ᶠ g : Family (K → ℝ) in gauss K D, ∀ x : Family X, Ev (x ∈ s) → B (x, g) :=
  eventually_gaussNet.mp h s hs

theorem fix (x : Family X) {B : Family X × Family (K → ℝ) → Prop}
    (h : ∀ᶠ p in gaussNet K D X, B p) :
    ∀ᶠ g : Family (K → ℝ) in gauss K D, B (x, g) :=
  (all (.singleton D x) h).mono fun _ hg => hg x (.of_forall (Finset.mem_singleton_self _))

theorem neBot (x : Family X) : (gaussNet K D X).NeBot :=
  ⟨fun h => (fix x (B := fun _ => False) (by rw [h]; exact eventually_bot)).exists.elim
    fun _ => id⟩

theorem of_gauss (X : Hy Type*) {B : Family (K → ℝ) → Prop}
    (h : Filter.Eventually B (gauss K D)) : ∀ᶠ p in gaussNet K D X, B p.2 :=
  eventually_gaussNet.mpr fun _ _ => h.mono fun _ hg _ _ => hg

/-- Reparameterize by any internal map. -/
theorem pull (f : Family (X → Y)) {B : Family Y × Family (K → ℝ) → Prop}
    (h : ∀ᶠ q in gaussNet K D Y, B q) :
    ∀ᶠ p in gaussNet K D X, B (f p.1, p.2) := by
  classical
  refine eventually_gaussNet.mpr fun s hs =>
    (all (hs.image f) h).mono fun g hg x hx =>
      hg (f x) (hx.mono fun h => Finset.mem_image_of_mem _ h)

/-- Realize one more parameter on a net. -/
theorem more {s : Family (Finset Y)} (hs : NetSize D s)
    {B : Family (X × Y) × Family (K → ℝ) → Prop}
    (h : ∀ᶠ q in gaussNet K D (X × Y), B q) :
    ∀ᶠ p in gaussNet K D X, ∀ y : Family Y, Ev (y ∈ s) → B ((p.1, y), p.2) :=
  eventually_gaussNet.mpr fun _ ht =>
    (all (ht.product hs) h).mono fun _ hg x hx y hy =>
      hg (x, y) ((hx.and hy).mono fun h => Finset.mem_product.mpr h)

/-- Simultaneous convenience form of `pull` and `more`. -/
theorem pull_more {s : Family (Finset Y)} (hs : NetSize D s) (f : Family (X → Y → Z))
    {B : Family Z × Family (K → ℝ) → Prop}
    (h : ∀ᶠ q in gaussNet K D Z, B q) :
    ∀ᶠ p in gaussNet K D X, ∀ y : Family Y, Ev (y ∈ s) → B (f p.1 y, p.2) := by
  exact more hs (pull (Function.uncurry f) h)

end gaussNet

instance : CountableInterFilter (gaussNet K D X) where
  countable_sInter_mem S hc h := by
    have : Countable S := hc.to_subtype
    intro s hs
    have e : ∀ᶠ g : Family (K → ℝ) in gauss K D,
        ∀ B : S, ∀ x : Family X, Ev (x ∈ s) → (@x, @g) ∈ B.val :=
      eventually_countable_forall.mpr fun B => h _ B.prop s hs
    exact e.mono fun g eg x hx B hB => eg ⟨B, hB⟩ x hx

/-! ## A rank argument -/

open MeasureTheory

/-- If at each point of a set, its rank (mass of all points worse or equal) is
at most `ε`, so is the mass of the set. No measurability is necessary. Score
by upper subsets of the reals (larger set = better score). -/
private theorem measure_rank {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (R : Ω → Set ℝ) (hR : ∀ g, IsUpperSet (R g))
    {ε : ℝ} (hε : 0 ≤ ε) (B : Set Ω)
    (hB : ∀ g ∈ B, μ.real {p | R p ⊆ R g} ≤ ε) :
    μ.real B ≤ ε := by
  -- If somebody in B achieves the best score, use its rank.
  by_cases h : ∃ g ∈ B, ∀ p ∈ B, R p ⊆ R g
  · obtain ⟨g, hg, hp⟩ := h
    exact (measureReal_mono (show B ⊆ {p | R p ⊆ R g} from fun _ => hp _)
      (measure_ne_top _ _)).trans (hB g hg)
  -- Otherwise find countably many elements of B with cofinal scores.
  have strict (g) (hg : g ∈ B) : ∃ p ∈ B, ¬ R p ⊆ R g := by
    by_contra! bad
    exact h ⟨g, hg, bad⟩
  let Q := {r : ℚ // ∃ g ∈ B, (r : ℝ) ∈ R g}
  choose f hBf hf using fun r : Q => r.prop
  let E (r : Q) := {p | R p ⊆ R (f r)}
  have sub : B ⊆ ⋃ r, E r := by
    intro g hg
    obtain ⟨g₁, h₁, s₁⟩ := strict g hg
    obtain ⟨g₂, h₂, s₂⟩ := strict g₁ h₁
    obtain ⟨u, hu, hu'⟩ := Set.not_subset.mp s₁
    obtain ⟨v, hv, hv'⟩ := Set.not_subset.mp s₂
    have lt : v < u := lt_of_not_ge fun le => hv' (hR _ le hu)
    obtain ⟨r, vr, ru⟩ := exists_rat_btwn lt
    let i : Q := ⟨r, g₂, h₂, hR _ vr.le hv⟩
    exact Set.mem_iUnion.mpr
      ⟨i, ((hR g).total (hR (f i))).resolve_right
        (fun s => hu' (hR g ru.le (s (hf i))))⟩
  have dir : Directed (· ⊆ ·) E := by
    intro i j
    rcases (hR (f i)).total (hR (f j)) with hij | hji
    · exact ⟨j, fun _ hi => Set.Subset.trans hi hij, subset_rfl⟩
    · exact ⟨i, subset_rfl, fun _ hj => Set.Subset.trans hj hji⟩
  have le_iff (s) : μ.real s ≤ ε ↔ μ s ≤ ENNReal.ofReal ε :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hε).symm
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
  rw [le_iff, dir.measure_iUnion]
  exact iSup_le fun i => (le_iff (E i)).mp (hB _ (hBf i))

section

variable {I : Type} [Fintype I] {d : ℝ}

/-- Rank better than the tail cutoff. -/
private def highRank (d : ℝ) (q : ℕ) (R : (I → ℝ) → Set ℝ) : Set (I → ℝ) :=
  {g | Real.exp (-((q : ℝ) * max 1 d)) < (gaussLaw I).real {p | R p ⊆ R g}}

private theorem highRank_good (d : ℝ) (q : ℕ) (R : (I → ℝ) → Set ℝ)
    (hR : ∀ g, IsUpperSet (R g)) : GaussGood d q (highRank d q R) :=
  measure_rank (gaussLaw I) R hR (Real.exp_pos _).le _ (fun _ hg => not_lt.mp hg)

private theorem highRank_dom {R : (I → ℝ) → Set ℝ} {q : ℕ} {g : I → ℝ}
    (hg : g ∈ highRank d q R) {S : Set (I → ℝ)} (hS : GaussGood d q S) :
    ∃ p ∈ S, R p ⊆ R g := by
  by_contra h
  have sub : {p | R p ⊆ R g} ⊆ Sᶜ := fun p hp hS => h ⟨p, hS, hp⟩
  exact not_le_of_gt hg ((measureReal_mono sub (measure_ne_top _ _)).trans hS)

/-- Finite simultaneous high probability. -/
theorem GaussGood.simultaneous {ι : Type*} {s : Finset ι} {n q : ℕ}
    (hs : s.card ≤ Real.exp (n * max 1 d)) (R : ι → Set (I → ℝ))
    (h : ∀ i ∈ s, GaussGood d (n + q) (R i)) :
    GaussGood d q {g | ∀ i ∈ s, g ∈ R i} := by
  have sub : {g | ∀ i ∈ s, g ∈ R i}ᶜ ⊆ ⋃ i ∈ s, (R i)ᶜ := by
    intro g hg
    change ¬ ∀ i ∈ s, g ∈ R i at hg
    push Not at hg
    obtain ⟨i, hi, hg⟩ := hg
    exact Set.mem_iUnion₂.mpr ⟨i, hi, hg⟩
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le ..).trans
  unfold GaussGood at h
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Nat.cast_add, add_mul, neg_add, ← add_assoc, add_neg_cancel, zero_add]

end

/-- **Domination** for any monotone threshold test, on nets.

Score noise by a set of thresholds passed; thresholds may depend on a parameter.
This set must be upper (higher thresholds easier). Then in the joint filter,
one dominates some member of **each** high-probability event.

The event can even be chosen based on the actual parameter and noise. For
example, if for our parameter, passing threshold `10` has high probability,
then we pass threshold `10` too. Likewise for an external budget property,
e.g. passing at some threshold bounded (up to the budget) by a given scale. -/
theorem gaussNet.rank (D : Hy ℝ) (R : Family (X → (K → ℝ) → Set ℝ))
    (hR : Ev (∀ x g, IsUpperSet (R x g))) :
    ∀ᶠ p in gaussNet K D X,
      ∀ ⦃Q : Family (K → ℝ) → Prop⦄, Filter.Eventually Q (gauss K D) →
        ∃ g : Family (K → ℝ), Q g ∧ Ev (R p.1 g ⊆ R p.1 p.2) := by
  refine eventually_gaussNet.mpr fun s hs => ?_
  obtain ⟨n, hn⟩ := hs.exp_bound
  intro q
  refine ⟨{g | ∀ x ∈ s, g ∈ highRank D (n + q) (R x)}, ?_, ?_⟩
  · filter_upwards [hn, hR] with _ hn hR
    exact GaussGood.simultaneous hn _ (fun x _ => highRank_good _ _ (R x) (hR x))
  · intro g hg x hx Q hQ
    obtain ⟨S, hS, hSQ⟩ := eventually_gauss.mp hQ (n + q)
    have ex : Ev (∃ f ∈ S, R x f ⊆ R x g) := by
      filter_upwards [hg, hx, hS] with _ hg hx hS
      exact highRank_dom (hg x hx) hS
    obtain ⟨f, hf⟩ := ev_exists'.mp ex
    obtain ⟨hf, h⟩ := ev_and.mp hf
    exact ⟨f, hSQ f hf, h⟩

/-! ## Applications and special cases -/

namespace gaussNet

/-- Dominate arbitrary scalar tests, even adaptive ones. -/
theorem rank_adaptive (D : Hy ℝ) (f : Family (X → (K → ℝ) → Y → ℝ)) :
    ∀ᶠ p in gaussNet K D X,
      ∀ ⦃Q : Family (K → ℝ) → Prop⦄, Filter.Eventually Q (gauss K D) →
        ∃ g : Family (K → ℝ), Q g ∧
          ∀ y : Family Y, ∃ z : Family Y, Ev (f p.1 p.2 y ≤ f p.1 g z) := by
  -- Use strict thresholds, the set of strict upper bounds.
  have mono : Ev (∀ x g, IsUpperSet {t | ∀ y, f x g y < t}) :=
    .of_forall (fun _ _ _ _ le h y => lt_of_lt_of_le (h y) le)
  filter_upwards [rank D (fun x g => {t | ∀ y, f x g y < t}) mono] with p hp
  intro Q hQ
  obtain ⟨g, hg, dom⟩ := hp hQ
  refine ⟨g, hg, fun y => ?_⟩
  have ex : Ev (∃ z, f p.1 p.2 y ≤ f p.1 g z) := by
    filter_upwards [dom] with _ h
    by_contra! bad
    exact lt_irrefl _ (@h _ bad y)
  have : ∀ [UIdx], Nonempty Y := fun [_] => ⟨y⟩
  exact ev_exists'.mp ex

theorem rank_scalar (D : Hy ℝ) (f : Family (X → (K → ℝ) → ℝ)) :
    ∀ᶠ p in gaussNet K D X,
      ∀ ⦃Q : Family (K → ℝ) → Prop⦄, Filter.Eventually Q (gauss K D) →
        ∃ g : Family (K → ℝ), Q g ∧ Ev (f p.1 p.2 ≤ f p.1 g) := by
  filter_upwards [rank_adaptive D (fun x g (_ : Unit) => f x g)] with p hp
  intro Q hQ
  obtain ⟨g, hg, dom⟩ := hp hQ
  obtain ⟨_, h⟩ := dom ()
  exact ⟨g, hg, h⟩

/-- An especially simple case: internal events of high probability prevail on nets,
including if not all parameters have high probability. -/
theorem of_event (D : Hy ℝ) (R : Family (X → (K → ℝ) → Prop)) :
    ∀ᶠ p in gaussNet K D X,
      (∀ᶠ g : Family (K → ℝ) in gauss K D, Ev (R p.1 g)) → Ev (R p.1 p.2) := by
  have mono : Ev (∀ x g, IsUpperSet {_t : ℝ | R x g}) := .of_forall (fun _ _ _ _ _ => id)
  filter_upwards [rank D (fun x g => {_t : ℝ | R x g}) mono] with p hp
  intro h
  obtain ⟨g, hg, dom⟩ := hp h
  filter_upwards [hg, dom] with _ hg h
  exact @h 0 hg

/-- **Universal estimates.** For each parameter value any estimate (even adaptive
in a further parameter) that holds with high probability prevails for nets. -/
theorem of_bound_adaptive (D : Hy ℝ) (f : Family (X → (K → ℝ) → Y → ℝ)) :
    ∀ᶠ p in gaussNet K D X, ∀ ⦃b : Budget⦄ ⦃A : Hy ℝ⦄,
      (∀ᶠ g : Family (K → ℝ) in gauss K D, ∀ y : Family Y, f p.1 g y ≲[b] A) →
      ∀ y : Family Y, f p.1 p.2 y ≲[b] A := by
  filter_upwards [rank_adaptive D (fun x g y => |f x g y|)] with p hp
  intro b A h y
  obtain ⟨g, hg, dom⟩ := hp h
  obtain ⟨z, hz⟩ := dom y
  exact (b.of_bound (Bound.of_abs_le hz)).trans (hg z)

theorem of_bound (D : Hy ℝ) (f : Family (X → (K → ℝ) → ℝ)) :
    ∀ᶠ p in gaussNet K D X, ∀ ⦃b : Budget⦄ ⦃A : Hy ℝ⦄,
      (∀ᶠ g : Family (K → ℝ) in gauss K D, f p.1 g ≲[b] A) → f p.1 p.2 ≲[b] A := by
  filter_upwards [rank_scalar D (fun x g => |f x g|)] with p hp
  intro b A h
  obtain ⟨g, hg, dom⟩ := hp h
  exact (b.of_bound (Bound.of_abs_le dom)).trans hg

end gaussNet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
