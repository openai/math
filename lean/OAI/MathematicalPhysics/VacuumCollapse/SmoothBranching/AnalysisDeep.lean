module

public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Depth filters

For simultaneous asymptotics in expanding-chamber time and launch index.
Several hypotheses are best expressed with such convergence:
we require both convergence as launch index `n` grows (uniform in time)
and convergence back in time for **each** launch. Instead of carrying
two hypotheses at each stage, we package this into one filter:

* `deep` means either launch index is large or cycle index is quite negative;
* `deepTime` means either launch index is large or time is quite negative.

Use `eventually_deeper` to split or combine. For example, if `h : ∀ᶠ i in deep, p i`,

* `(eventually_deeper.mp h).1`: eventually in launch index, all cycles.
* `(eventually_deeper.mp h).2`: any **fixed** launch, deep enough cycles.

For `Tendsto` or `TendsCAt`, pull back through `tendsto_deeper_mk`,
`comap_fst_le_deeper`, etc. For rates with respect to
`max i.1 (-i.2)` use `deeper_atBot_eq` (`deep_eq` for Nat).

The components are linked by writing time `t` as `k * P + phase`:
see `eventually_deepTime` and `tendsto_deepTime_prod`.

In many results, physical interest pertains only to sufficiently late launches;
but `deep` asymptotics concerns *all* launches. Thus in constructing sequences
bad early launches may need to be artificially padded (e.g., by limiting
periodic profiles).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Set Topology

/-- Regime where either the launch index is large or the second index
is in the deep regime described by `l`. -/
def deeper {ι : Type*} (l : Filter ι) : Filter (ℕ × ι) :=
  comap Prod.fst atTop ⊔ comap Prod.snd l

abbrev deep : Filter (ℕ × ℤ) := deeper atBot

abbrev deepTime : Filter (ℕ × ℝ) := deeper atBot

section

variable {ι : Type*} {l : Filter ι} {p : ℕ × ι → Prop} {X : Type*} {m : Filter X} {f : X → ℕ × ι}

lemma comap_fst_le_deeper : comap Prod.fst atTop ≤ deeper l :=
  le_sup_left

lemma comap_snd_le_deeper : comap Prod.snd l ≤ deeper l :=
  le_sup_right

lemma tendsto_deeper_of_fst (h : Tendsto (fun x => (f x).1) m atTop) :
    Tendsto f m (deeper l) :=
  (tendsto_comap_iff.mpr h).mono_right comap_fst_le_deeper

lemma tendsto_deeper_of_snd (h : Tendsto (fun x => (f x).2) m l) :
    Tendsto f m (deeper l) :=
  (tendsto_comap_iff.mpr h).mono_right comap_snd_le_deeper

lemma tendsto_deeper_mk (i : ℕ) : Tendsto (Prod.mk i) l (deeper l) :=
  tendsto_deeper_of_snd tendsto_id

lemma eventually_deeper' :
    (∀ᶠ i in deeper l, p i) ↔ (∀ᶠ i in atTop, ∀ j, p (i, j)) ∧ ∀ᶠ j in l, ∀ i, p (i, j) := by
  rw [deeper, eventually_sup, eventually_comap, eventually_comap]
  apply and_congr
  · refine eventually_congr <| Eventually.of_forall fun i => ⟨fun h j => h (i, j) rfl, ?_⟩
    rintro h ⟨_, j⟩ rfl
    exact h j
  refine eventually_congr <| Eventually.of_forall fun j => ⟨fun h i => h (i, j) rfl, ?_⟩
  rintro h ⟨i, _⟩ rfl
  exact h i

lemma eventually_deeper :
    (∀ᶠ i in deeper l, p i) ↔ (∀ᶠ i in atTop, ∀ j, p (i, j)) ∧ ∀ i, ∀ᶠ j in l, p (i, j) := by
  refine eventually_deeper'.trans ⟨fun ⟨h, g⟩ => ⟨h, fun i => g.mono fun _ e => e i⟩, ?_⟩
  rintro ⟨h, g⟩
  refine ⟨h, ?_⟩
  obtain ⟨n, hn⟩ := eventually_atTop.1 h
  filter_upwards [(eventually_all_finite (finite_lt_nat n)).2 (fun i _ => g i)] with j hj i
  rcases lt_or_ge i n with e | e
  · exact hj i e
  exact hn i e j

lemma tendsto_deeper_iff {g : ℕ × ι → X} :
    Tendsto g (deeper l) m ↔ Tendsto g (comap Prod.fst atTop) m ∧
      ∀ i, Tendsto (fun j => g (i, j)) l m := by
  refine ⟨fun h => ⟨h.mono_left comap_fst_le_deeper, fun i => h.comp (tendsto_deeper_mk i)⟩, ?_⟩
  rintro ⟨h, k⟩ s hs
  exact eventually_deeper.mpr
    ⟨(eventually_comap.mp (h.eventually hs)).mono fun i e j => e (i, j) rfl, fun i => k i hs⟩

lemma Extensions.Filter.Tendsto.deeper {g : ι → X} (h : Tendsto g l m) :
    Tendsto (fun i => (i.1, g i.2)) (deeper l) (deeper m) :=
  tendsto_sup.mpr ⟨tendsto_deeper_of_fst tendsto_comap,
    tendsto_deeper_of_snd (h.comp tendsto_comap)⟩

instance deeper_neBot [h : l.NeBot] : (deeper l).NeBot :=
  (tendsto_deeper_mk 0).neBot

lemma eventually_deeper_atBot [Ring ι] [LinearOrder ι] [IsStrictOrderedRing ι]
    [Archimedean ι] :
    (∀ᶠ i in deeper atBot, p i) ↔ ∃ b : ι, ∀ i, b ≤ max (i.1 : ι) (-i.2) → p i := by
  rw [eventually_deeper']
  constructor
  · rintro ⟨h, g⟩
    obtain ⟨n, hn⟩ := eventually_atTop.mp h
    obtain ⟨x, hx⟩ := eventually_atBot.mp g
    refine ⟨max ↑n (-x), ?_⟩
    rintro ⟨i, j⟩ hij
    rcases le_max_iff.mp hij with e | e
    · exact hn i (Nat.cast_le.mp ((le_max_left ..).trans e)) j
    exact hx j (neg_le_neg_iff.mp ((le_max_right ..).trans e)) i
  rintro ⟨b, hb⟩
  exact ⟨(tendsto_atTop.mp tendsto_natCast_atTop_atTop b).mono fun i hi j =>
      hb (i, j) (hi.trans (le_max_left ..)),
    (tendsto_atTop.mp tendsto_neg_atBot_atTop b).mono fun j hj i =>
      hb (i, j) (hj.trans (le_max_right ..))⟩

lemma deeper_atBot_eq [Ring ι] [LinearOrder ι] [IsStrictOrderedRing ι] [Archimedean ι] :
    deeper atBot = comap (fun i : ℕ × ι => max (i.1 : ι) (-i.2)) atTop := by
  apply Filter.ext
  intro s
  rw [← eventually_mem_set, ← eventually_mem_set, eventually_deeper_atBot, eventually_comap,
    eventually_atTop]
  exact exists_congr fun _ => ⟨fun h _ hx i e => h i (e ▸ hx), fun h i hi => h _ hi i rfl⟩

lemma deep_eq : deep = comap (fun i => max i.1 (-i.2).toNat) atTop := by
  apply Filter.ext
  intro s
  rw [← eventually_mem_set, ← eventually_mem_set, eventually_deeper_atBot, eventually_comap,
    eventually_atTop]
  constructor <;> rintro ⟨n, hn⟩
  · exact ⟨n.toNat, fun _ hk i hi => hn i (by omega)⟩
  · exact ⟨n, fun i hi => hn _ (by omega) i rfl⟩

end

section Time
open Extensions

variable {P t : ℝ} {k : ℤ}

/-- Cycle index, relative to some fixed period `P`. -/
def cycle (P t : ℝ) : ℤ := ⌊t / P⌋

/-- Time within a cycle. -/
def phase (P t : ℝ) : ℝ := t - cycle P t * P

lemma cycle_eq_iff (hP : 0 < P) :
    cycle P t = k ↔ t ∈ Ico (k * P) (k * P + P) := by
  rw [cycle, Int.floor_eq_iff, le_div_iff₀ hP, div_lt_iff₀ hP, add_mul, one_mul]
  exact Iff.rfl

lemma mem_cycle (hP : 0 < P) (t : ℝ) :
    t ∈ Ico (cycle P t * P) (cycle P t * P + P) :=
  (cycle_eq_iff hP).mp rfl

lemma cycle_add_phase (P t : ℝ) : cycle P t * P + phase P t = t :=
  add_sub_cancel ..

lemma phase_mem (hP : 0 < P) (t : ℝ) : phase P t ∈ Ico 0 P :=
  ⟨sub_nonneg.mpr (mem_cycle hP t).1, sub_lt_iff_lt_add'.mpr (mem_cycle hP t).2⟩

lemma cycle_mul_add (k : ℤ) (ht : t ∈ Ico 0 P) : cycle P (k * P + t) = k :=
  (cycle_eq_iff (ht.1.trans_lt ht.2)).mpr ⟨le_add_of_nonneg_right ht.1, by gcongr; exact ht.2⟩

lemma phase_mul_add (k : ℤ) (ht : t ∈ Ico 0 P) : phase P (k * P + t) = t := by
  rw [phase, cycle_mul_add k ht, add_sub_cancel_left]

lemma cycle_right (hP : 0 < P) (t : ℝ) :
    ∀ᶠ s in 𝓝[≥] t, cycle P s = cycle P t := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (mem_cycle hP t).2)] with s hs e
  exact (cycle_eq_iff hP).mpr ⟨((mem_cycle hP t).1).trans hs, e⟩

lemma tendsto_cycle (hP : 0 < P) : Tendsto (cycle P) atBot atBot :=
  tendsto_floor_atBot.comp (tendsto_id.atBot_div_const hP)

lemma tendsto_cycle_deep (hP : 0 < P) :
    Tendsto (fun i => (i.1, cycle P i.2)) deepTime deep :=
  (tendsto_cycle hP).deeper

lemma tendsto_deepTime (hP : 0 < P) (t : ℝ) :
    Tendsto (fun i => (i.1, i.2 * P + t)) deep deepTime :=
  (tendsto_atBot_add_const_right _ t
    ((tendsto_intCast_atBot_iff.mpr tendsto_id).atBot_mul_const hP)).deeper

lemma eventually_deepTime_bdd {p : ℕ × ℝ → Prop} (hP : 0 < P)
    (hp : ∀ᶠ i in deepTime, p i) (C : ℝ) :
    ∀ᶠ i in deep, ∀ t ≤ C, p (i.1, i.2 * P + t) := by
  obtain ⟨a, ha⟩ := eventually_deeper_atBot.mp hp
  refine ((tendsto_deepTime hP C).eventually
    (eventually_deeper_atBot.mpr ⟨a, fun _ h => show a ≤ _ from h⟩)).mono ?_
  exact fun i hi t ht => ha _ (hi.trans (by dsimp; gcongr))

lemma eventually_deepTime_Ico (hP : 0 < P) {p : ℕ × ℝ → Prop} :
    (∀ᶠ i in deepTime, p i) ↔
      ∀ᶠ i in deep, ∀ t ∈ Ico 0 P, p (i.1, i.2 * P + t) := by
  refine ⟨fun h => (eventually_deepTime_bdd hP h P).mono fun _ h t ht => h t ht.2.le, fun h => ?_⟩
  refine ((tendsto_cycle_deep hP).eventually h).mono fun i h => ?_
  have h := h _ (phase_mem hP i.2)
  dsimp only at h
  rw [cycle_add_phase] at h
  exact h

lemma eventually_deepTime (hP : 0 < P) {p : ℕ × ℝ → Prop} :
    (∀ᶠ i in deepTime, p i) ↔
      ∀ᶠ i in deep, ∀ t ∈ Icc 0 P, p (i.1, i.2 * P + t) :=
  ⟨fun h => (eventually_deepTime_bdd hP h P).mono fun _ h t ht => h t ht.2,
    fun h => (eventually_deepTime_Ico hP).mpr
      (h.mono fun _ h t ht => h t (Ico_subset_Icc_self ht))⟩

lemma tendsto_deepTime_prod (hP : 0 < P) (t : ℝ) :
    Tendsto (fun z => (z.1.1, z.1.2 * P + z.2)) (deep ×ˢ 𝓝 t) deepTime :=
  fun _ hs => eventually_prod_iff.mpr
    ⟨_, eventually_deepTime_bdd hP hs (t + 1), _, ge_mem_nhds (lt_add_one t),
      fun {_} hi {_} ht => hi _ ht⟩

end Time

/-! Gluing continuous paths defined cycle by cycle. -/

section Glue

variable {X : Type*} {P : ℝ}

/-- Attach successive periods' worth of paths to a path on ℝ. -/
def cycleGlue (P : ℝ) (f : ℤ → ℝ → X) (t : ℝ) : X :=
  f (cycle P t) (phase P t)

lemma cycleGlue_right (hP : 0 < P) (f : ℤ → ℝ → X) (t : ℝ) :
    cycleGlue P f =ᶠ[𝓝[≥] t] (fun s => f (cycle P t) (s - cycle P t * P)) :=
  (cycle_right hP t).mono fun _ h => by rw [cycleGlue, phase, h]

lemma cycleGlue_mul_add {t : ℝ} (f : ℤ → ℝ → X) (k : ℤ) (ht : t ∈ Ico 0 P) :
    cycleGlue P f (k * P + t) = f k t := by
  rw [cycleGlue, cycle_mul_add k ht, phase_mul_add k ht]

lemma cycleGlue_mul_add_closed {f : ℤ → ℝ → X} (hP : 0 < P) (glue : ∀ k, f k P = f (k + 1) 0)
    (k : ℤ) {t : ℝ} (ht : t ∈ Icc 0 P) :
    cycleGlue P f (k * P + t) = f k t := by
  rcases ht.2.lt_or_eq with h | rfl
  · exact cycleGlue_mul_add _ _ ⟨ht.1, h⟩
  rw [glue, ← cycleGlue_mul_add f (k + 1) ⟨le_rfl, hP⟩,
    add_zero, Int.cast_add, Int.cast_one, add_mul, one_mul]

lemma continuous_cycleGlue [TopologicalSpace X] {f : ℤ → ℝ → X} (hP : 0 < P)
    (hf : ∀ k, ContinuousOn (f k) (Icc 0 P)) (glue : ∀ k, f k P = f (k + 1) 0) :
    Continuous (cycleGlue P f) := by
  have hc (k : ℤ) : ContinuousOn (cycleGlue P f) (Icc (k * P) (k * P + P)) := by
    have m : MapsTo (· - k * P) (Icc (k * P) (k * P + P)) (Icc 0 P) :=
      fun _ ht => ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
    refine ((hf k).comp (continuousOn_id.sub continuousOn_const) m).congr fun t ht => ?_
    have e := cycleGlue_mul_add_closed hP glue k (m ht)
    rw [add_sub_cancel] at e
    exact e
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let k := cycle P t
  have hl := hc (k - 1)
  rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_add_cancel] at hl
  have h := hl.union_of_isClosed (hc k) isClosed_Icc isClosed_Icc
  have d : k * P - P < k * P := sub_lt_self _ hP
  rw [Icc_union_Icc_eq_Icc d.le (le_add_of_nonneg_right hP.le)] at h
  exact h.continuousAt (Icc_mem_nhds (d.trans_le (mem_cycle hP t).1) (mem_cycle hP t).2)

end Glue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
