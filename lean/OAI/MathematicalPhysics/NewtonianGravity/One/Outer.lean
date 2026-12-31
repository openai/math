module

public import OAI.MathematicalPhysics.NewtonianGravity.One.OuterDefs
import OAI.MathematicalPhysics.NewtonianGravity.One.Order
import OAI.MathematicalPhysics.NewtonianGravity.Growth.Transport
import OAI.MathematicalPhysics.NewtonianGravity.Bound
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Fiberwise compactness arguments

`Above l o a` means that `a` eventually exceeds any given function of `o`.
Intuitively, the choice of a design `o i` is at a previous level of quantification;
`a` tends to infinity with the design held fixed. Similarly we may have
compact sets in our hypotheses that can vary with the design (`OuterCompact`).

In compactness arguments with many inputs and constraints, it helps to be able
to work with **limits at a fixed design**, even when `l` is not of the form
of a composition of filters. Here is a way to do this with ultrafilters.
Work "eventually for `p` in `fibers l o`", where `p.1` is a design
and `p.2` an ultrafilter (fiber).
In this sense eventually:
* On the fiber, the design `o i` is fixed at `p.1` and `a` tends to infinity.
* Quantities bounded per design have limits along the fiber (in proper spaces).
* Any given eventual condition of `l` holds eventually along the fiber.

Conversely, we can transfer eventual conclusions from here back to `l`.
See `transfer`.

Typical use: for an eventual conclusion,

```
refine (transfer o).mp ?_
filter_upwards [fibers_self l o, fibers_eventually o h, ha.fibers, hx.fibers, hy.fibers ha]
  with p hp h ha hx hy
obtain ⟨z, hz⟩ := hx
...
```

Now proving it along the fiber, with
`hp` fixing the design,
`h` giving any hypotheses that hold eventually along `l`,
`ha` saying `a` tends to infinity (from `Above`),
`hz` saying `x` tends to `z` (from `OuterBound`), and
`hy` saying `y` tends to zero (from `Tiny`).
Use `p.2.toFilter` in eventual statements if needed.

For a tameness conclusion (e.g., evaluation of a fixed formula,
before composing), see `Tame.of_lim`. Other transfer:
`OuterCompact.of_lim`, `OuterBound.of_lim`, `OuterUnit.of_lim`.
-/

public section

open Set Filter Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.One

variable {ι κ ι' κ' : Type*} {l : Filter ι} {o : ι → κ} {a : ι → ℝ}

/-- `f k` are test filters for compactness arguments. We require that any
family of conditions large along all `f k` is large on the diagonal. -/
@[expose] def FiberTests (l : Filter ι) (o : ι → κ) (f : κ → Filter ι) : Prop :=
  ∀ P : κ → ι → Prop, (∀ k, ∀ᶠ i in f k, P k i) → ∀ᶠ i in l, P (o i) i

theorem FiberTests.inf {f g : κ → Filter ι} (hf : FiberTests l o f) (hg : FiberTests l o g) :
    FiberTests l o (fun k => f k ⊓ g k) := by
  intro P hP
  choose s hs t ht h using fun k => eventually_inf.mp (hP k)
  exact ((hf (fun k i => i ∈ s k) hs).and (hg (fun k i => i ∈ t k) ht)).mono
    fun _ => h _ _

/-- Filter of design-wise ultrafilter tests. See `eventually_fibers` for its
characterization: eventually `P` means `P` holds for a family of tests that
suffice to judge all eventual statements (see `FiberTests`, `transfer`).
-/
def fibers (l : Filter ι) (o : ι → κ) : Filter (κ × Ultrafilter ι) := {
  sets := {S | ∃ f, FiberTests l o f ∧ ∀ k (u : Ultrafilter ι), (u : Filter ι) ≤ f k → (k, u) ∈ S}
  univ_sets := ⟨fun _ => ⊤, fun _ h => Eventually.of_forall fun i => eventually_top.mp (h _) i,
    fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨_, hf, h⟩ sub => ⟨_, hf, fun _ _ hu => sub (h _ _ hu)⟩
  inter_sets := fun ⟨_, hf, h⟩ ⟨_, hg, h'⟩ =>
    ⟨_, hf.inf hg, fun _ _ hu =>
      ⟨h _ _ (le_inf_iff.mp hu).1, h' _ _ (le_inf_iff.mp hu).2⟩⟩
}

theorem eventually_fibers {P : κ × Ultrafilter ι → Prop} :
    (∀ᶠ p in fibers l o, P p) ↔
      ∃ f, FiberTests l o f ∧ ∀ k (u : Ultrafilter ι), (u : Filter ι) ≤ f k → P (k, u) :=
  Iff.rfl

attribute [irreducible] fibers

theorem transfer_design {P : κ → ι → Prop} :
    (∀ᶠ p in fibers l o, ∀ᶠ i in p.2, P p.1 i) ↔ (∀ᶠ i in l, P (o i) i) := by
  rw [eventually_fibers]
  constructor
  · rintro ⟨_, hf, h⟩
    exact hf P fun k => mem_iff_ultrafilter.mpr (h k)
  · intro h
    exact ⟨fun k => principal {i | P k i},
      fun _ hs => h.mono fun _ => eventually_principal.mp (hs _) _,
      fun _ _ hu => le_principal_iff.mp hu⟩

theorem transfer (o : ι → κ) {P : ι → Prop} :
    (∀ᶠ p in fibers l o, ∀ᶠ i in p.2, P i) ↔ (∀ᶠ i in l, P i) :=
  transfer_design (P := fun _ => P)

theorem fibers_eventually (o : ι → κ) {P : ι → Prop} (h : ∀ᶠ i in l, P i) :
    ∀ᶠ p in fibers l o, ∀ᶠ i in p.2, P i :=
  (transfer o).mpr h

theorem fibers_self (l : Filter ι) (o : ι → κ) :
    ∀ᶠ p in fibers l o, ∀ᶠ i in p.2, o i = p.1 :=
  (transfer_design (P := fun k i => o i = k)).mpr (Eventually.of_forall fun _ => rfl)

theorem tendsto_fibers {r : ι' → ι} {l' : Filter ι'} (h : Tendsto r l' l) (o : ι → κ) :
    Tendsto (fun p => (p.1, p.2.map r)) (fibers l' (o ∘ r)) (fibers l o) := by
  intro P hP
  obtain ⟨f, hf, hp⟩ := eventually_fibers.mp hP
  refine eventually_fibers.mpr ⟨fun k => comap r (f k), ?_, fun k u hu =>
    hp k (u.map r) (map_le_iff_le_comap.mpr hu)⟩
  intro Q hQ
  have h' := hf (fun k i => ∀ i', r i' = i → Q k i') (fun k => eventually_comap.mp (hQ k))
  exact (h.eventually h').mono fun i h => h i rfl

variable {E F : Type*}

theorem transfer_directed {A : κ → Type*} [∀ k, Nonempty (A k)]
    (P : ∀ k, A k → ι → Prop) (hd : ∀ k, Directed (· ≤ ·) (P k)) :
    (∀ᶠ p in fibers l o, ∃ c, ∀ᶠ i in p.2, P p.1 c i) ↔
      ∃ C : ∀ k, A k, ∀ᶠ i in l, P (o i) (C (o i)) i := by
  constructor
  · rintro h
    obtain ⟨_, hf, hp⟩ := eventually_fibers.mp h
    choose C hC using fun k => (Growth.exists_eventually_ultra (hd k)).mpr (hp k)
    exact ⟨C, hf (fun k => P k (C k)) hC⟩
  · rintro ⟨C, hC⟩
    exact ((transfer_design (P := fun k => P k (C k))).mpr hC).mono fun p hp => ⟨_, hp⟩

theorem fibers_le {f : κ → Filter ι} :
    (∀ᶠ p in fibers l o, (p.2 : Filter ι) ≤ f p.1) ↔ FiberTests l o f :=
  ⟨fun h P hp => (transfer_design (P := P)).mp
    (h.mono fun _ h => (hp _).filter_mono h),
   fun hf => eventually_fibers.mpr ⟨f, hf, fun _ _ h => h⟩⟩

theorem above_iff_fibers :
    Above l o a ↔ ∀ᶠ p in fibers l o, Tendsto a p.2 atTop := by
  constructor
  · intro h
    have ht : FiberTests l o (fun _ => comap a atTop) := by
      intro P hp
      choose C hC using fun k => eventually_atTop.mp (eventually_comap.mp (hp k))
      exact (h C).mono fun i hi => hC (o i) _ hi.le _ rfl
    exact (fibers_le.mpr ht).mono fun _ h => tendsto_iff_comap.mpr h
  · intro h C
    exact (transfer_design (P := fun k i => C k < a i)).mp
      (h.mono fun _ h => h.eventually (eventually_gt_atTop _))

alias ⟨Above.fibers, _⟩ := above_iff_fibers

@[elab_without_expected_type]
theorem Above.comp_tendsto (h : Above l o a) {r : ι' → ι} {l' : Filter ι'} (hr : Tendsto r l' l) :
    Above l' (o ∘ r) (a ∘ r) :=
  fun C => hr.eventually (h C)

theorem Above.tendsto (h : Above l o a) : Tendsto a l atTop :=
  tendsto_atTop.2 fun c => (h (fun _ => c)).mono fun _ => le_of_lt

theorem fibers_finite {x : ι → E} {s : κ → Set E} (hs : ∀ k, (s k).Finite)
    (h : ∀ᶠ i in l, x i ∈ s (o i)) :
    ∀ᶠ p in fibers l o, ∃ e ∈ s p.1, ∀ᶠ i in p.2, x i = e := by
  filter_upwards [(transfer_design (P := fun k i => x i ∈ s k)).mpr h] with p hp
  exact (Ultrafilter.eventually_exists_mem_iff (hs p.1)).mp
    (hp.mono fun _ h => ⟨_, h, rfl⟩)

theorem Above.split {x : ι → κ'} {s : κ → Set κ'} (ha : Above l o a)
    (hs : ∀ k, (s k).Finite) (h : ∀ᶠ i in l, x i ∈ s (o i)) :
    Above l x a := by
  intro C
  refine (transfer o).mp ?_
  filter_upwards [ha.fibers, fibers_finite hs h] with p hp hx
  obtain ⟨k, _, hk⟩ := hx
  filter_upwards [hk, hp.eventually (eventually_gt_atTop (C k))] with i hi ha
  rwa [hi]

/-! ### Fiberwise compactness -/

section Topological
variable [TopologicalSpace E] [TopologicalSpace F] {x : ι → E} {s : κ → Set E}

protected theorem OuterCompact.fibers (h : OuterCompact l o x s) :
    ∀ᶠ p in fibers l o, ∃ z ∈ s p.1, Tendsto x p.2 (𝓝 z) := by
  obtain ⟨K, hK, h⟩ := h
  filter_upwards [(transfer_design (P := fun k i => x i ∈ K k)).mpr h] with p hp
  obtain ⟨z, hz, h⟩ := isCompact_iff_ultrafilter_le_nhds.mp (hK p.1).1 (p.2.map x)
    (le_principal_iff.mpr hp)
  exact ⟨z, (hK _).2 hz, h⟩

theorem OuterCompact.of_fibers
    (h : ∀ᶠ p in OAI.MathematicalPhysics.NewtonianGravity.One.fibers l o, ∃ K, IsCompact K ∧
      K ⊆ s p.1 ∧ ∀ᶠ i in p.2, x i ∈ K) :
    OuterCompact l o x s := by
  let A k := {K : Set E // IsCompact K ∧ K ⊆ s k}
  have : ∀ k, Nonempty (A k) := fun k => ⟨∅, isCompact_empty, empty_subset _⟩
  obtain ⟨K, hK⟩ := (transfer_directed (fun k (K : A k) i => x i ∈ K.1)
    (fun _ a b => ⟨⟨_, a.2.1.union b.2.1, union_subset a.2.2 b.2.2⟩,
      fun _ => Or.inl, fun _ => Or.inr⟩)).mp (h.mono fun _ ⟨K, hc, hs, h⟩ => ⟨⟨K, hc, hs⟩, h⟩)
  exact ⟨fun k => (K k).1, fun k => (K k).2, hK⟩

theorem OuterCompact.of_lim [LocallyCompactSpace E]
    (h : ∀ᶠ p in fibers l o, ∃ z, Tendsto x p.2 (𝓝 z) ∧ s p.1 ∈ 𝓝 z) :
    OuterCompact l o x s := by
  refine .of_fibers (h.mono ?_)
  rintro p ⟨z, hz, hs⟩
  obtain ⟨K, hk, hz', hsub⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hs)
  exact ⟨K, hk, hsub.trans interior_subset, hz (mem_interior_iff_mem_nhds.mp hz')⟩

namespace OuterCompact

@[elab_without_expected_type]
theorem comp_tendsto (h : OuterCompact l o x s) {r : ι' → ι} {l' : Filter ι'}
    (hr : Tendsto r l' l) :
    OuterCompact l' (o ∘ r) (x ∘ r) s :=
  let ⟨K, hK, h⟩ := h; ⟨K, hK, hr.eventually h⟩

theorem mem (h : OuterCompact l o x s) : ∀ᶠ i in l, x i ∈ s (o i) :=
  let ⟨_, hK, h⟩ := h; h.mono fun _ hi => (hK _).2 hi

theorem mono (h : OuterCompact l o x s) {t : κ → Set E} (hst : ∀ k, s k ⊆ t k) :
    OuterCompact l o x t :=
  let ⟨K, hK, h⟩ := h; ⟨K, fun k => ⟨(hK k).1, (hK k).2.trans (hst k)⟩, h⟩

@[elab_without_expected_type]
theorem prod (h : OuterCompact l o x s) {t : κ → Set F} {y : ι → F}
    (h' : OuterCompact l o y t) :
    OuterCompact l o (fun i => (x i, y i)) (fun k => s k ×ˢ t k) :=
  let ⟨K, hK, h⟩ := h
  let ⟨K', hK', h'⟩ := h'
  ⟨fun k => K k ×ˢ K' k, fun k =>
    ⟨(hK k).1.prod (hK' k).1, prod_mono (hK k).2 (hK' k).2⟩, h.and h'⟩

theorem map (h : OuterCompact l o x s) (f : κ → E → F) {t : κ → Set F}
    (hc : ∀ k, ContinuousOn (f k) (s k)) (hm : ∀ k, MapsTo (f k) (s k) (t k)) :
    OuterCompact l o (fun i => f (o i) (x i)) t :=
  let ⟨K, hK, h⟩ := h
  ⟨fun k => f k '' K k, fun k =>
    ⟨(hK k).1.image_of_continuousOn ((hc k).mono (hK k).2),
      image_subset_iff.mpr (fun _ hz => hm k ((hK k).2 hz))⟩,
    h.mono fun _ hz => mem_image_of_mem _ hz⟩

end OuterCompact
end Topological

section
variable [SeminormedAddCommGroup E] {x : ι → E}

@[elab_without_expected_type]
theorem OuterBound.comp_tendsto (h : OuterBound l o x) {r : ι' → ι} {l' : Filter ι'}
    (hr : Tendsto r l' l) :
    OuterBound l' (o ∘ r) (x ∘ r) :=
  h.imp fun _ => hr.eventually

theorem OuterBound.compact [ProperSpace E] (h : OuterBound l o x) :
    InCompact l o x univ :=
  let ⟨C, h⟩ := h
  ⟨fun k => Metric.closedBall 0 (C k), fun _ => ⟨isCompact_closedBall .., subset_univ _⟩,
    h.mono fun _ hi => mem_closedBall_zero_iff.mpr hi⟩

protected theorem OuterBound.fibers [ProperSpace E] (h : OuterBound l o x) :
    ∀ᶠ p in fibers l o, ∃ z, Tendsto x p.2 (𝓝 z) :=
  h.compact.fibers.mono fun _ ⟨z, _, h⟩ => ⟨z, h⟩

theorem OuterBound.of_fibers
    (h : ∀ᶠ p in fibers l o, ∃ C, ∀ᶠ i in p.2, ‖x i‖ ≤ C) :
    OuterBound l o x :=
  (transfer_directed (fun _ C i => ‖x i‖ ≤ C)
    (fun _ => Monotone.directed_le (fun _ _ h _ hi => le_trans hi h))).mp h

theorem OuterBound.of_lim
    (h : ∀ᶠ p in fibers l o, ∃ z, Tendsto x p.2 (𝓝 z)) :
    OuterBound l o x :=
  .of_fibers (h.mono fun _ ⟨_, hz⟩ =>
    ⟨_, hz.norm.eventually (ge_mem_nhds (lt_add_one _))⟩)

theorem OuterCompact.bound {s : κ → Set E} (h : OuterCompact l o x s) :
    OuterBound l o x :=
  .of_lim (h.fibers.mono fun _ ⟨z, _, h⟩ => ⟨z, h⟩)

theorem Above.bar (ha : Above l o a) : Above l o (fun i => scaleBar (a i)) :=
  fun C => (ha C).mono fun _ hi =>
    hi.trans_le ((le_abs_self _).trans (abs_le_scaleBar _))

theorem OuterBound.moderate (h : OuterBound l o x) (ha : Above l o a) :
    Moderate l a x :=
  let ⟨C, h⟩ := h
  moderate_iff.mpr ⟨1, (h.and (ha.bar C)).mono fun _ ⟨hi, hC⟩ =>
    (hi.trans hC.le).trans_eq (pow_one _).symm⟩

namespace OuterUnit

@[elab_without_expected_type]
theorem comp_tendsto (h : OuterUnit l o x) {r : ι' → ι} {l' : Filter ι'}
    (hr : Tendsto r l' l) :
    OuterUnit l' (o ∘ r) (x ∘ r) :=
  h.imp fun _ => hr.eventually

theorem bound (h : OuterUnit l o x) : OuterBound l o x :=
  h.imp fun _ h => h.mono fun _ => And.left

theorem modUnit (h : OuterUnit l o x) (ha : Above l o a) :
    ModUnit l a x := by
  refine ⟨h.bound.moderate ha, 1, ?_⟩
  obtain ⟨C, h⟩ := h
  filter_upwards [h, ha.bar C] with i hi hC
  simpa only [pow_one, norm_one] using hi.2.trans
    (mul_le_mul_of_nonneg_right hC.le (norm_nonneg _))

theorem of_fibers
    (h : ∀ᶠ p in fibers l o, ∃ C, ∀ᶠ i in p.2, ‖x i‖ ≤ C ∧ 1 ≤ C * ‖x i‖) :
    OuterUnit l o x :=
  (transfer_directed (fun _ C i => ‖x i‖ ≤ C ∧ 1 ≤ C * ‖x i‖)
    (fun _ => Monotone.directed_le (fun _ _ h _ hi => ⟨hi.1.trans h, hi.2.trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩))).mp h

end OuterUnit
end

variable [NormedAddCommGroup E] {x : ι → E}

protected theorem OuterUnit.fibers [ProperSpace E] (h : OuterUnit l o x) :
    ∀ᶠ p in fibers l o, ∃ z, z ≠ 0 ∧ Tendsto x p.2 (𝓝 z) := by
  have hb := h.bound.fibers
  obtain ⟨C, h⟩ := h
  filter_upwards [hb, (transfer_design (P := fun k i => 1 ≤ C k * ‖x i‖)).mpr
      (h.mono fun _ => And.right)] with p hb' hp
  obtain ⟨z, hz⟩ := hb'
  have hz' := ge_of_tendsto (hz.norm.const_mul (C p.1)) hp
  exact ⟨z, by rintro rfl; rw [norm_zero, mul_zero] at hz'; exact zero_lt_one.not_ge hz', hz⟩

theorem OuterUnit.of_lim
    (h : ∀ᶠ p in fibers l o, ∃ z, z ≠ 0 ∧ Tendsto x p.2 (𝓝 z)) :
    OuterUnit l o x := by
  refine .of_fibers (h.mono ?_)
  rintro p ⟨z, hz, h⟩
  let C := max ‖z‖ ‖z‖⁻¹ + 1
  have hC : 1 < C * ‖z‖ := by
    rw [← div_lt_iff₀ (norm_pos_iff.mpr hz), one_div]
    exact (le_max_right ..).trans_lt (lt_add_one _)
  exact ⟨C, (h.norm.eventually (ge_mem_nhds
      ((le_max_left ..).trans_lt (lt_add_one _)))).and
    ((h.norm.const_mul C).eventually (le_mem_nhds hC))⟩

/-! ### Perturbations and tameness via fibers -/

protected theorem Tiny.fibers (h : Tiny l a x) (ha : Above l o a) :
    ∀ᶠ p in fibers l o, Tendsto x p.2 (𝓝 0) := by
  filter_upwards [ha.bar.fibers, fibers_eventually o (tiny_iff.mp h 1)] with p hp h'
  exact squeeze_zero_norm' (by simp only [pow_one] at h'; exact h') hp.inv_tendsto_atTop

theorem tendsto_of_sub_tendsto {z : E} {y : ι → E}
    (h : Tendsto (fun i => y i - x i) l (𝓝 0)) (hx : Tendsto x l (𝓝 z)) :
    Tendsto y l (𝓝 z) := by
  simpa only [sub_add_cancel, zero_add] using h.add hx

variable [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : ι → E → F} {k : ℕ}

theorem TameJet.of_fibers (ha : Above l o a)
    (h : ∀ᶠ p in fibers l o, ∃ C, ∀ᶠ i in p.2, CBound k (f i) (x i) C) :
    TameJet k l a x f := by
  refine ⟨1, (transfer o).mp ?_⟩
  filter_upwards [ha.bar.fibers, h] with p hp hc
  obtain ⟨C, hC⟩ := hc
  filter_upwards [hC, hp.eventually (eventually_ge_atTop C)] with i hi hC
  rw [pow_one, abs_one, mul_one]
  exact hi.mono hC

/-- Tameness via a smooth limit point on each fiber. -/
theorem Tame.of_lim (ha : Above l o a)
    (h : ∀ᶠ p in fibers l o, ∃ z g, Tendsto x p.2 (𝓝 z) ∧
      ContDiffAt ℝ k g z ∧ (∀ᶠ i in p.2, f i = g)) :
    Tame k l a x f := by
  have ha' := ha.comp_tendsto (micro_fst (a := a) (x := x))
  refine ⟨.of_fibers ha' ?_⟩
  filter_upwards [tiny_micro.fibers ha', (tendsto_fibers micro_fst o).eventually h]
    with p hp hg
  obtain ⟨z, g, hz, hg, hf⟩ := hg
  rw [Ultrafilter.coe_map, tendsto_map'_iff] at hz
  have hz' : Tendsto Prod.snd p.2 (𝓝 z) :=
    tendsto_of_sub_tendsto (x := fun i => x i.1) hp hz
  have hf' : ∀ᶠ i in p.2.toFilter, f i.1 = g := hf
  exact ⟨jNorm k g z + 1,
    ((hz'.eventually ((cBound_jNorm hg).eventually (lt_add_one _))).and hf').mono
      fun _ ⟨hi, hf⟩ => by rw [hf]; exact hi⟩

theorem OuterCompact.tame {s : κ → Set E} (hx : OuterCompact l o x s) (ha : Above l o a)
    (g : κ → E → F) (hg : ∀ j z, z ∈ s j → ContDiffAt ℝ k (g j) z) :
    Tame k l a x (fun i => g (o i)) := by
  refine .of_lim ha ?_
  filter_upwards [hx.fibers, fibers_self l o] with p hp hp'
  obtain ⟨z, hs, hz⟩ := hp
  exact ⟨z, _, hz, hg _ _ hs, hp'.mono fun _ => congrArg g⟩

theorem ModIso.of_lim [CompleteSpace E] {A : ι → E →L[ℝ] F} (ha : Above l o a)
    (h : ∀ᶠ p in fibers l o, ∃ B, Tendsto A p.2 (𝓝 B) ∧ B.IsInvertible) :
    ModIso l a A := by
  constructor
  · exact (OuterBound.of_lim (h.mono fun _ ⟨B, hB, _⟩ => ⟨B, hB⟩)).moderate ha
  · exact (transfer o).mp (h.mono fun _ ⟨B, hB, iB⟩ =>
      hB.eventually (ContinuousLinearEquiv.isOpen.mem_nhds iB))
  · refine (OuterBound.of_lim (h.mono ?_)).moderate ha
    rintro p ⟨B, hB, iB⟩
    exact ⟨_, (iB.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp hB⟩

end OAI.MathematicalPhysics.NewtonianGravity.One
