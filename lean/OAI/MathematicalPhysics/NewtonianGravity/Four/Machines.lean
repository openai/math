module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Measure
import OAI.MathematicalPhysics.NewtonianGravity.Four.Metric

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Four

open MeasureTheory Set

namespace Codes

/-! ## Prefix cylinders -/

def weight (p : List Bool) : ℝ := 2⁻¹ ^ p.length

def start (p : List Bool) : ℚ :=
  truncation (fun k ↦ p[k]?.getD false) p.length

def stop (p : List Bool) : ℚ :=
  start p + 2⁻¹ ^ p.length

def cyl (p : List Bool) : Set ℝ :=
  Ico (start p) (stop p)

theorem weight_pos (p : List Bool) : 0 < weight p :=
  pow_pos (inv_pos.mpr zero_lt_two) _

theorem weight_append (p q : List Bool) : weight (p ++ q) = weight p * weight q := by
  simp only [weight, List.length_append, pow_add]

theorem stop_cast (p : List Bool) : (stop p : ℝ) = start p + weight p := by
  simp only [stop, weight, Rat.cast_add, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]

theorem cyl_nonempty (p : List Bool) : (cyl p).Nonempty := by
  rw [cyl, nonempty_Ico, stop_cast]
  exact lt_add_of_pos_right _ (weight_pos p)

theorem cyl_subset (p : List Bool) : cyl p ⊆ Ico 0 1 := by
  rw [cyl, stop_cast]
  exact Ico_subset_Ico (Rat.cast_nonneg.mpr (truncation_nonneg _ _)) (truncation_bound _ _)

/-- The interval cylinders agree with bit prefixes, including boundary conventions. -/
theorem mem_cyl {x : ℝ} (hx : x ∈ Ico 0 1) (p : List Bool) :
    x ∈ cyl p ↔ ∀ i (h : i < p.length), p[i] = binary x i := by
  rw [cyl, stop_cast, start, weight, ← binary_prefix hx]
  refine forall₂_congr fun i hi ↦ ?_
  rw [List.getElem?_eq_getElem hi, Option.getD_some, eq_comm]

theorem cyl_subset_of_prefix {p q : List Bool} (h : p <+: q) : cyl q ⊆ cyl p :=
  fun _ hx ↦ (mem_cyl (cyl_subset q hx) p).mpr fun i hi ↦
    (h.getElem hi).trans ((mem_cyl (cyl_subset q hx) q).mp hx i _)

theorem comparable {p q : List Bool} {x : ℝ} (hp : x ∈ cyl p) (hq : x ∈ cyl q) :
    p <+: q ∨ q <+: p := by
  have hx := cyl_subset p hp
  rw [mem_cyl hx] at hp hq
  simpa [List.prefix_iff_getElem, hp, hq] using (le_total p.length q.length)

private theorem exists_mem_cyl {x : ℝ} (hx : x ∈ Ico 0 1) (n : ℕ) :
    ∃ p : List Bool, p.length = n ∧ x ∈ cyl p :=
  ⟨.ofFn (n := n) (binary x ∘ Fin.val), by simp [mem_cyl hx]⟩

theorem cyl_replicate (k : ℕ) :
    cyl (List.replicate k false) = Ico 0 ((2⁻¹ : ℝ) ^ k) := by
  have h : start (List.replicate k false) = 0 := by
    unfold start truncation
    apply Finset.sum_eq_zero
    intro k' hk
    beta_reduce
    rw [List.getElem?_eq_getElem (Finset.mem_range.mp hk), List.getElem_replicate,
      Option.getD_some, ite_eq_right Bool.false_ne_true]
  simp only [cyl, stop_cast, h, Rat.cast_zero, weight, List.length_replicate, zero_add]

/-! ## Measure summation -/

open scoped ENNReal

open Classical

def region (P : List Bool → Prop) : Set ℝ :=
  {x | ∃ p, P p ∧ x ∈ cyl p}

theorem region_subset (P : List Bool → Prop) : region P ⊆ Ico 0 1 := by
  rintro _ ⟨p, -, hp⟩
  exact cyl_subset p hp

theorem region_finite (P : List Bool → Prop) : volume (region P) ≠ ∞ :=
  ((measure_mono (region_subset P)).trans_lt
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne

theorem measurableSet_region (P : List Bool → Prop) : MeasurableSet (region P) := by
  rw [region, ofPred_exists]
  exact MeasurableSet.iUnion fun _ ↦ (MeasurableSet.const _).inter measurableSet_Ico

/-- The weights of a prefix-free set sum to the measure of its union of cylinders. -/
theorem hasSum_weights (P : List Bool → Prop)
    (h : ∀ p q, P p → P q → p <+: q → p = q) :
    HasSum (fun p ↦ if P p then weight p else 0) (volume.real (region P)) := by
  let s (p) := {x | P p ∧ x ∈ cyl p}
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro p q hpq
    apply disjoint_left.mpr
    intro x hp hq
    exact hpq ((comparable hp.2 hq.2).elim (h p q hp.1 hq.1)
      fun hqp ↦ (h q p hq.1 hp.1 hqp).symm)
  have hm (p) : MeasurableSet (s p) := (MeasurableSet.const _).inter measurableSet_Ico
  have eq : region P = ⋃ p, s p := ofPred_exists _
  rw [eq]
  apply (hasSum_measureReal hd hm (eq ▸ region_finite P)).congr_fun
  intro p
  by_cases hp : P p
  · rw [ite_eq_left hp, show s p = cyl p from ext fun _ ↦ and_iff_right hp,
      cyl, Real.volume_real_Ico, stop_cast, add_sub_cancel_left, max_eq_left (weight_pos p).le]
  · rw [ite_eq_right hp, show s p = ∅ from eq_empty_of_forall_notMem fun _ h ↦ hp h.1,
      measureReal_empty]

end Codes

namespace PrefixMachine

open Codes Classical

variable {o : Oracle} (U : PrefixMachine o)

/-- Event that a tape starts with some program for output `i`. -/
def event (i : ℕ) : Set ℝ := region (fun p ↦ U.outputs p i)

theorem mass_eq (i) : U.mass i = volume.real (U.event i) :=
  (hasSum_weights (fun p ↦ U.outputs p i)
    (fun _ _ hp hq h ↦ (U.prefix_free hp hq h).1)).tsum_eq

theorem hasSum_mass (i) :
    HasSum (fun p ↦ if U.outputs p i then weight p else 0) (U.mass i) := by
  rw [mass_eq]
  exact hasSum_weights (fun p ↦ U.outputs p i) (fun _ _ hp hq h ↦ (U.prefix_free hp hq h).1)

theorem prefix_free_halts {p q : List Bool} (hp : U.halts p) (hq : U.halts q) (h : p <+: q) :
    p = q :=
  hp.elim fun _ hp ↦ hq.elim fun _ hq ↦ (U.prefix_free hp hq h).1

theorem prob_eq : U.prob = volume.real (region U.halts) :=
  (hasSum_weights _ (fun _ _ ↦ U.prefix_free_halts)).tsum_eq

theorem hasSum_prob :
    HasSum (fun p ↦ if U.halts p then weight p else 0) U.prob := by
  rw [prob_eq]
  exact hasSum_weights _ (fun _ _ ↦ U.prefix_free_halts)

theorem mass_nonneg (i) : 0 ≤ U.mass i :=
  U.mass_eq i ▸ measureReal_nonneg

theorem prob_nonneg : 0 ≤ U.prob :=
  U.prob_eq ▸ measureReal_nonneg

theorem prob_le_one : U.prob ≤ 1 := calc
  U.prob = volume.real (region U.halts) := U.prob_eq
  _ ≤ volume.real (Ico (0 : ℝ) 1) :=
    measureReal_mono (region_subset _) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  _ = 1 := by rw [Real.volume_real_Ico, sub_zero, max_eq_left zero_le_one]

/-- The mass distributed over outputs is precisely the probability of halting. -/
theorem hasSum : HasSum U.mass U.prob := by
  have hd : Pairwise (Function.onFun Disjoint U.event) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨_, hp, hp'⟩ ⟨_, hq, hq'⟩
    exact hij ((comparable hp' hq').elim
      (fun h ↦ (U.prefix_free hp hq h).2) fun h ↦ (U.prefix_free hq hp h).2.symm)
  have eq : region U.halts = ⋃ i, U.event i := by
    ext
    rw [mem_iUnion]
    exact ⟨fun ⟨p, ⟨i, hp⟩, h⟩ ↦ ⟨i, p, hp, h⟩, fun ⟨i, p, hp, h⟩ ↦ ⟨p, ⟨i, hp⟩, h⟩⟩
  rw [prob_eq, eq, funext U.mass_eq]
  exact hasSum_measureReal hd (fun _ ↦ measurableSet_region _) (eq ▸ region_finite _)

/-! ## Simulation -/

variable {U} {V W : PrefixMachine o} {c d : List Bool}

theorem Simulates.halts_iff (h : U.Simulates V c) (p) :
    U.halts (c ++ p) ↔ V.halts p :=
  exists_congr (h.1 p)

theorem Simulates.trans (h : U.Simulates V c) (g : V.Simulates W d) :
    U.Simulates W (c ++ d) := by
  constructor
  · intro p i; rw [List.append_assoc, h.1, g.1]
  · intro p hp hph
    have hc : c <+: p :=
      (List.prefix_or_prefix_of_prefix (List.prefix_append c d) hp).elim id fun hpc ↦
        h.2 p hpc hph ▸ List.prefix_refl _
    obtain ⟨q, rfl⟩ := hc
    rw [List.prefix_append_right_inj] at hp
    rw [g.2 q hp ((h.halts_iff q).mp hph)]

theorem Simulates.universal (h : U.Simulates V c) (hv : V.Universal) : U.Universal :=
  fun W ↦ (hv W).elim fun _ hd ↦ ⟨_, h.trans hd⟩

/-- Programs beginning with the simulation prefix contribute these masses. -/
theorem Simulates.contribution (h : U.Simulates V c) (i) :
    HasSum (fun p ↦ if c <+: p ∧ U.outputs p i then weight p else 0)
      (weight c * V.mass i) := by
  have hinj : Function.Injective (c ++ ·) := fun _ _ ↦ List.append_cancel_left
  rw [← hinj.hasSum_iff fun p hp ↦ ite_eq_right fun hp' ↦ hp hp'.1]
  refine ((V.hasSum_mass i).mul_left _).congr_fun fun p ↦ ?_
  simp only [Function.comp_apply, List.prefix_append, h.1, true_and, weight_append, mul_ite,
    mul_zero]

/-- What the other programs must contribute besides the simulation subtree. -/
theorem Simulates.residual (h : U.Simulates V c) (i) :
    HasSum (fun p ↦ if ¬ c <+: p ∧ U.outputs p i then weight p else 0)
      (U.mass i - weight c * V.mass i) := by
  refine ((U.hasSum_mass i).sub (h.contribution i)).congr_fun fun p ↦ ?_
  by_cases hp : c <+: p
  · simp only [hp, not_true_eq_false, false_and, ↓reduceIte, true_and, sub_self]
  · simp only [hp, not_false_eq_true, true_and, false_and, ↓reduceIte, sub_zero]

theorem Simulates.bound (h : U.Simulates V c) (i) :
    weight c * V.mass i ≤ U.mass i := by
  rw [← sub_nonneg]
  exact hasSum_le (fun p ↦ ite_nonneg (weight_pos p).le le_rfl) hasSum_zero (h.residual i)

/-- Add another machine's graph, with prefix `c`, if no existing program
conflicts with that prefix. -/
theorem addSimulation (W U : PrefixMachine o) (c : List Bool)
    (safe : ∀ ⦃p i⦄, W.outputs p i → ¬(c <+: p ∨ p <+: c)) :
    ∃ V : PrefixMachine o, V.Simulates U c ∧
      ∀ i, V.mass i = weight c * U.mass i + W.mass i := by
  let g p i := (∃ q, c ++ q = p ∧ U.outputs q i) ∨ W.outputs p i
  have he : Comp o g := by
    have := U.enumerable
    have := W.enumerable
    unfold g; effective
  have pf : ∀ ⦃p q i j⦄, g p i → g q j → p <+: q → p = q ∧ i = j := by
    rintro p q i j (⟨a, rfl, ha⟩ | hp) (⟨b, rfl, hb⟩ | hq) h
    · rw [List.prefix_append_right_inj] at h
      obtain ⟨rfl, rfl⟩ := U.prefix_free ha hb h
      exact ⟨rfl, rfl⟩
    · exact (safe hq (.inl ((List.prefix_append _ _).trans h))).elim
    · exact (safe hp (List.prefix_or_prefix_of_prefix (List.prefix_append _ _) h)).elim
    · exact W.prefix_free hp hq h
  let V : PrefixMachine o := ⟨_, he, pf⟩
  have sim : V.Simulates U c := by
    constructor
    · intro p i
      constructor
      · rintro (⟨q, hq, h⟩ | h)
        · rwa [← List.append_cancel_left hq]
        · exact (safe h (.inl (List.prefix_append _ _))).elim
      · exact fun h ↦ .inl ⟨p, rfl, h⟩
    · rintro p hp ⟨i, (⟨a, rfl, -⟩ | h)⟩
      · exact hp.eq_of_length (le_antisymm hp.length_le (List.prefix_append _ _).length_le)
      · exact (safe h (.inr hp)).elim
  refine ⟨V, sim, fun i ↦ ?_⟩
  rw [← sub_eq_iff_eq_add']
  refine (sim.residual i).unique ((W.hasSum_mass i).congr_fun fun p ↦ ?_)
  have iff : (¬ c <+: p ∧ V.outputs p i) ↔ W.outputs p i := by
    constructor
    · rintro ⟨hp, (⟨_, rfl, -⟩ | h)⟩
      · exact (hp (List.prefix_append _ _)).elim
      · exact h
    · exact fun h ↦ ⟨fun hc ↦ safe h (.inl hc), .inr h⟩
  simp only [iff]

end PrefixMachine

open Filter Topology

variable {o : Oracle}

namespace Codes

/-! ## Universal simulation -/

/-- Prefix to index a simulation. -/
def tag (n : ℕ) : List Bool := List.replicate n true ++ [false]

@[local effective] theorem comp_tag : Comp o tag := by
  unfold tag; effective

theorem tag_prefix {m n} (h : tag m <+: tag n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => cases (List.cons_prefix_cons.mp h).1
  | succ m ih =>
    cases n with
    | zero => cases (List.cons_prefix_cons.mp h).1
    | succ n => exact congrArg _ (ih (List.cons_prefix_cons.mp h).2)

theorem tag_unique {m n} {p : List Bool} (h : tag m <+: p) (h' : tag n <+: p) : m = n :=
  (List.prefix_or_prefix_of_prefix h h').elim tag_prefix (fun h ↦ (tag_prefix h).symm)

/-- The valid parts of an arbitrary graph enumeration. Discard proposals conflicting with
*any* proposal so far (even discarded), which suffices to ensure compatibility and is no
restriction if simulating a valid prefix machine. -/
def valid (f : ℕ → Option (List Bool × ℕ)) (p : List Bool) (i : ℕ) : Prop :=
  ∃ s, f s = some (p, i) ∧ ∀ t ≤ s, (f t).elim True
    (fun z ↦ (p <+: z.1 ∨ z.1 <+: p) → p = z.1 ∧ i = z.2)

@[local effective] theorem comp_valid : Comp o valid := by
  unfold valid
  simp only [List.prefix_iff_eq_take]
  effective

variable {f : ℕ → Option (List Bool × ℕ)}

theorem valid_prefix_free {p q i j} (hp : valid f p i) (hq : valid f q j) (h : p <+: q) :
    p = q ∧ i = j := by
  obtain ⟨s, hs, hs'⟩ := hp
  obtain ⟨t, ht, ht'⟩ := hq
  rcases le_total t s with le | le
  · specialize hs' t le
    rw [ht] at hs'
    exact hs' (.inl h)
  · specialize ht' s le
    rw [hs] at ht'
    obtain ⟨hqp, hji⟩ := ht' (.inr h)
    exact ⟨hqp.symm, hji.symm⟩

theorem valid_iff (V : PrefixMachine o)
    (hf : ∀ p i, V.outputs p i ↔ ∃ s, f s = some (p, i)) (p i) :
    valid f p i ↔ V.outputs p i := by
  constructor
  · exact fun ⟨s, hs, _⟩ ↦ (hf _ _).mpr ⟨s, hs⟩
  intro hp
  obtain ⟨s, hs⟩ := (hf _ _).mp hp
  refine ⟨s, hs, fun t _ ↦ ?_⟩
  cases h : f t with
  | none => trivial
  | some z =>
    have hq : V.outputs z.1 z.2 := (hf _ _).mpr ⟨t, h⟩
    rintro (h | h)
    · exact V.prefix_free hp hq h
    · obtain ⟨hqp, hji⟩ := V.prefix_free hq hp h
      exact ⟨hqp.symm, hji.symm⟩

/-- Universal prefix machines uniform in the oracle. -/
theorem universal :
    ∃ U : ∀ o, PrefixMachine o, (∀ o, (U o).Universal) ∧ Comp 0 (fun o ↦ (U o).outputs) := by
  -- Enumerate all c.e. graphs.
  obtain ⟨P, hP, univ⟩ := Comp.universal (List Bool × ℕ)
  obtain ⟨f, hf, enum⟩ := Comp.enum (p := fun z : Oracle × ℕ ↦ P z.1 z.2) (o := 0)
    (by effective)
  let g o p i := ∃ n q, tag n ++ q = p ∧ valid (f (o, n)) q i
  have hg : Comp 0 g := by unfold g; effective
  have pf (o) : ∀ ⦃p q i j⦄, g o p i → g o q j → p <+: q → p = q ∧ i = j := by
    rintro _ _ i j ⟨m, p, rfl, hp⟩ ⟨n, q, rfl, hq⟩ h
    obtain rfl := tag_unique ((List.prefix_append _ _).trans h) (List.prefix_append _ _)
    rw [List.prefix_append_right_inj] at h
    obtain ⟨rfl, rfl⟩ := valid_prefix_free hp hq h
    exact ⟨rfl, rfl⟩
  refine ⟨fun o ↦ ⟨g o, hg.lift.app Comp.orcl, pf o⟩, ?_, hg⟩
  intro o V
  have := V.enumerable
  obtain ⟨n, hn⟩ := univ o (fun z ↦ V.outputs z.1 z.2) (by effective)
  have hv : ∀ p i, valid (f (o, n)) p i ↔ V.outputs p i := valid_iff V (by
    intro p i
    rw [← enum]
    change _ ↔ P o n (p, i)
    rw [hn])
  refine ⟨tag n, ?_, ?_⟩
  · intro p i
    constructor
    · rintro ⟨m, q, h, hq⟩
      have hm : tag m <+: tag n ++ p := ⟨q, h⟩
      obtain rfl := tag_unique hm (List.prefix_append _ _)
      rw [← List.append_cancel_left h]
      exact (hv _ _).mp hq
    · exact fun hp ↦ ⟨n, p, rfl, (hv _ _).mpr hp⟩
  · rintro _ h ⟨_, m, _, rfl, -⟩
    obtain rfl := tag_prefix ((List.prefix_append _ _).trans h)
    exact h.eq_of_length (le_antisymm h.length_le (List.prefix_append _ _).length_le)

/-! ## Probability and mass are left-c.e. -/

@[local effective] theorem comp_weight : Comp o weight := by
  unfold weight
  effective
  intro; exact two_ne_zero

open Classical

theorem lower_weights {α : Type} [Rep α] {P : α → List Bool → Prop}
    [∀ a p, Decidable (P a p)] {m : α → ℝ}
    (hs : ∀ a, HasSum (fun p ↦ if P a p then weight p else 0) (m a))
    (h : Comp o P) :
    Comp o (fun a ↦ lower (m a)) := by
  refine Comp.lower_of_hasSum hs ?_ fun _ p ↦ ite_nonneg (weight_pos p).le le_rfl
  exact Comp.curry (CutRep.comp_lower_ite (by effective) (by effective) (by effective)
    (fun _ _ ↦ (weight_pos _).le))

variable (U : PrefixMachine o)

theorem lower_mass : Comp o (fun i ↦ lower (U.mass i)) := by
  have := U.enumerable
  exact lower_weights U.hasSum_mass (by effective)

theorem lower_prob : Comp o (lower U.prob) :=
  Comp.lower_of_hasSum' U.hasSum (lower_mass U) U.mass_nonneg

/-- A left-c.e. family of Omega numbers, indexed by oracle. -/
theorem omegas :
    ∃ X : Oracle → ℝ, Comp 0 (fun o ↦ lower (X o)) ∧ ∀ o, IsOmega o (X o) := by
  obtain ⟨U, hu, hc⟩ := universal
  refine ⟨fun o ↦ (U o).prob, ?_, fun o ↦ ⟨_, hu o, rfl⟩⟩
  apply lower_weights (fun o ↦ (U o).hasSum_prob)
  unfold PrefixMachine.halts
  effective

/-! ## Omega computes the jump over the oracle -/

/-- Given the oracle and halting probability, decide halting by the amount of weight left.
Specifically, for any program of weight w, semidecide its failure to halt by asking whether
the other halting programs contribute strictly more than total − w. -/
theorem decide_halts {p : Oracle} (ho : Comp p o) (hx : Comp p U.prob) :
    Comp p (fun q ↦ ans (U.halts q)) := by
  have h : Comp p U.halts := by
    have := U.enumerable.mono ho
    unfold PrefixMachine.halts
    effective
  -- Omit the contribution at q from the total.
  let f q := if U.halts q then weight q else 0
  have hs (q) : HasSum (fun r ↦ if r ≠ q ∧ U.halts r then weight r else 0)
      (U.prob - f q) := by
    refine (U.hasSum_prob.sub (hasSum_ite_eq q (f q))).congr_fun fun r ↦ ?_
    by_cases hr : r = q
    · simp only [hr, ne_eq, not_true_eq_false, false_and, ↓reduceIte, f, sub_self]
    · simp only [hr, ne_eq, not_false_eq_true, true_and, ↓reduceIte, sub_zero]
  have h' := lower_weights (o := p) hs (by effective)
  have : Comp p (fun q ↦ U.prob - weight q < U.prob - f q) := by effective
  apply h.ans_of_both
  apply this.congr_iff
  intro q
  simp only [sub_lt_sub_iff_left, f]
  split
  · rename_i hq; exact iff_of_false (lt_irrefl _) (not_not.mpr hq)
  · exact iff_of_true (weight_pos q) ‹_›

/-- Compile a partial computable function, given by its graph. Unary input program. -/
theorem compile (hu : U.Universal) {G : ℕ → ℕ → Prop} (h : Comp o G)
    (hg : ∀ n i j, G n i → G n j → i = j) :
    ∃ c, ∀ n i, U.outputs (c ++ tag n) i ↔ G n i := by
  let f (p : List Bool) i := ∃ n, p = tag n ∧ G n i
  have pf : ∀ ⦃p q i j⦄, f p i → f q j → p <+: q → p = q ∧ i = j := by
    rintro _ _ i j ⟨n, rfl, hi⟩ ⟨m, rfl, hj⟩ h
    obtain rfl := tag_prefix h
    exact ⟨rfl, hg _ _ _ hi hj⟩
  obtain ⟨c, sim⟩ := hu ⟨f, by unfold f; effective, pf⟩
  refine ⟨c, fun n i ↦ (sim.1 _ _).trans ⟨?_, fun hi ↦ ⟨_, rfl, hi⟩⟩⟩
  rintro ⟨m, e, hi⟩
  have h : tag n <+: tag m := e ▸ List.prefix_refl _
  obtain rfl := tag_prefix h
  exact hi

theorem unary (hu : U.Universal) {g : ℕ → ℕ} (cg : Comp o g) :
    ∃ c > 0, ∀ k, c / (2 : ℝ) ^ k ≤ U.mass (g k) := by
  obtain ⟨s, h⟩ := compile U hu (G := fun k i ↦ g k = i)
    (by effective) (fun _ _ _ hi hj ↦ hi.symm.trans hj)
  refine ⟨weight s / 2, half_pos (weight_pos s), fun k ↦ ?_⟩
  refine le_trans ?_ (le_hasSum (U.hasSum_mass (g k)) (s ++ tag k)
    (fun p _ ↦ ite_nonneg (weight_pos p).le le_rfl))
  rw [ite_eq_left ((h k _).mpr rfl), weight_append]
  rw [show weight (tag k) = (2⁻¹ : ℝ) ^ (tag k).length from rfl,
    show (tag k).length = k + 1 by simp [tag], pow_succ, inv_pow]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (2 : ℝ)⁻¹]

theorem mass_pos (hu : U.Universal) (i) : 0 < U.mass i :=
  let ⟨_, hc, h⟩ := unary U hu Comp.id
  (div_pos hc (pow_pos zero_lt_two i)).trans_le (h i)

end Codes

open Codes

/-- Survival/halting bridge: summing all outputs gives the halting probability. -/
theorem IsUniversalLaw.isOmega {m : ℕ → ℝ} (hm : IsUniversalLaw o m) :
    IsOmega o (∑' i, m i) := by
  obtain ⟨U, hu, rfl⟩ := hm
  exact ⟨U, hu, U.hasSum.tsum_eq.symm⟩

theorem exists_isOmega (o : Oracle) : ∃ x, IsOmega o x := by
  obtain ⟨_, _, h⟩ := omegas
  exact ⟨_, h o⟩

namespace IsOmega

variable {p : Oracle} {x : ℝ}

theorem comp_lower (hx : IsOmega o x) : Comp o (lower x) := by
  obtain ⟨U, -, rfl⟩ := hx
  exact lower_prob U

/-- Ω is computable in the jump of the oracle. -/
theorem comp_jump (hx : IsOmega o x) : Comp (jump o) x :=
  hx.comp_lower.of_lower_jump'

attribute [local effective] comp_tag in
/-- Ω and the oracle together compute the jump. -/
theorem jump_comp (hx : IsOmega o x) (ho : Comp p o) (hx' : Comp p x) :
    Comp p (jump o) := by
  obtain ⟨U, hu, rfl⟩ := hx
  obtain ⟨c, h⟩ := compile U hu
    (G := fun n i ↦ halts o (Nat.unpair n).1 (Nat.unpair n).2 ∧ i = n)
    (by effective) (fun _ _ _ hi hj ↦ hi.2.trans hj.2.symm)
  have := decide_halts U ho hx'
  have hc : Comp p (fun n ↦ (ans (U.halts (c ++ tag n))).toNat) := by effective
  apply hc.congr
  intro n
  simp only [PrefixMachine.halts, h, exists_and_left, exists_eq, and_true, jump]

theorem not_comp (hx : IsOmega o x) : ¬ Comp o x :=
  fun h ↦ Comp.not_jump (hx.jump_comp Comp.orcl h)

theorem mem_Ioo (hx : IsOmega o x) : x ∈ Ioo 0 1 := by
  have h : x ∈ Icc 0 1 := by
    obtain ⟨U, -, rfl⟩ := hx
    exact ⟨U.prob_nonneg, U.prob_le_one⟩
  refine ⟨h.1.lt_of_ne ?_, h.2.lt_of_ne ?_⟩
  · rintro rfl; exact hx.not_comp (by effective)
  · rintro rfl; exact hx.not_comp (by effective)

end IsOmega

namespace Codes

/-! ## Kraft–Chaitin allocation

For output laws (and reserving a simulation prefix), we only need the semimeasure
consequence of Kraft–Chaitin, not codes of specified lengths. So we use an interval version
of the same allocation: give successive requests successive intervals of the requested
lengths, and issue as many programs as needed, of varying lengths, for each interval.
This also lets us take arbitrary rational requests, not just dyadic ones.

### Issuing programs for one request

We first give the mathematical part of this construction (one request, then many), then
effectiveness below.
-/

section

/-- Cylinder strictly inside a rational claim interval. -/
def Inside (a b : ℚ) (p : List Bool) : Prop := a < start p ∧ stop p < b

/-- First cylinder strictly inside. Determined by finitely many rational comparisons. -/
def Issued (a b : ℚ) (p : List Bool) : Prop :=
  Inside a b p ∧ ∀ n, n < p.length → ¬ Inside a b (p.take n)

variable {a b : ℚ} {p q : List Bool}

theorem Issued.subset (h : Issued a b p) : cyl p ⊆ Ioo (a : ℝ) b :=
  fun _ hx ↦ ⟨lt_of_lt_of_le (Rat.cast_lt.mpr h.1.1) hx.1,
    lt_trans hx.2 (Rat.cast_lt.mpr h.1.2)⟩

theorem Issued.prefix_free (hp : Issued a b p) (hq : Issued a b q) (h : p <+: q) :
    p = q :=
  h.eq_of_length (h.length_le.eq_or_lt.resolve_right fun lt ↦
    hq.2 _ lt (by rw [← List.prefix_iff_eq_take.mp h]; exact hp.1))

theorem exists_issued {x : ℝ} (hx : x ∈ Ico 0 1) (hx' : x ∈ Ioo (a : ℝ) b) :
    ∃ p, Issued a b p ∧ x ∈ cyl p := by
  have h : {p | Inside a b p ∧ x ∈ cyl p}.Nonempty := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
      (lt_min (sub_pos.mpr hx'.1) (sub_pos.mpr hx'.2)) (inv_lt_one_of_one_lt₀ one_lt_two)
    obtain ⟨p, rfl, hp⟩ := exists_mem_cyl hx n
    change weight p < _ at hn
    obtain ⟨hl, hr⟩ := lt_min_iff.mp hn
    refine ⟨p, ⟨(Rat.cast_lt (K := ℝ)).mp ?_, (Rat.cast_lt (K := ℝ)).mp ?_⟩, hp⟩
    · exact lt_trans (lt_sub_comm.mp hl)
        (sub_lt_iff_lt_add.mpr ((stop_cast p) ▸ hp.2))
    · rw [stop_cast]
      exact (add_le_add_left hp.1 _).trans_lt (lt_sub_iff_add_lt'.mp hr)
  obtain ⟨p, ⟨hp, hpx⟩, hpmin⟩ := (measure (List.length (α := Bool))).wf.has_min _ h
  refine ⟨p, ⟨hp, ?_⟩, hpx⟩
  intro n hn hq
  have hlen : (p.take n).length < p.length := by
    rw [List.length_take]; exact (min_le_left ..).trans_lt hn
  exact hpmin _ ⟨hq, cyl_subset_of_prefix (List.take_prefix ..) hpx⟩ hlen

end

/-! ### Request pools -/

/-- A stream of rational weight requests for programs outputting each `i`. -/
structure Requests (m : ℕ → ℝ) where
  q : ℕ → ℕ → ℚ
  nonneg : ∀ i n, 0 ≤ q i n
  hasSum : ∀ i, HasSum (fun n ↦ (q i n : ℝ)) (m i)

namespace Requests

variable {m : ℕ → ℝ} (S : Requests m) {t : ℝ}

/-- Requested weight in the combined enumeration. -/
def pay (n : ℕ) : ℚ := S.q (Nat.unpair n).1 (Nat.unpair n).2

theorem pay_pair (i n : ℕ) : S.pay (Nat.pair i n) = S.q i n := by
  rw [pay, Nat.unpair_pair]

theorem pay_nonneg (n) : 0 ≤ S.pay n := S.nonneg _ _

theorem hasSum_pay (hm : HasSum m t) : HasSum (fun n ↦ (S.pay n : ℝ)) t := by
  let f : ℕ × ℕ → ℝ := fun p ↦ S.q p.1 p.2
  have row (i) : HasSum (fun n ↦ f (i, n)) (m i) := S.hasSum _
  have nn : 0 ≤ f := fun p ↦ Rat.cast_nonneg.mpr (S.nonneg p.1 p.2)
  have hs : Summable f := by
    rw [summable_prod_of_nonneg nn]
    exact ⟨fun i ↦ (row i).summable, hm.summable.congr fun i ↦ (row i).tsum_eq.symm⟩
  change HasSum (f ∘ Nat.pairEquiv.symm) t
  rw [Nat.pairEquiv.symm.hasSum_iff, hm.unique (hs.hasSum.prod_fiberwise row)]
  exact hs.hasSum

/-- Start of a request's interval; `d` is an offset to allow for a reserved subtree. -/
def cut (d : ℚ) (r : ℕ) : ℚ := d + ∑ n ∈ Finset.range r, S.pay n

theorem cut_step (d r) : S.cut d (r + 1) = S.cut d r + S.pay r := by
  rw [cut, Finset.sum_range_succ, cut, add_assoc]

theorem cut_mono (d) : Monotone (fun r ↦ (S.cut d r : ℝ)) := by
  refine monotone_nat_of_le_succ fun r ↦ ?_
  rw [cut_step]
  exact Rat.cast_le.mpr (le_add_of_nonneg_right (S.pay_nonneg r))

theorem cut_tendsto (d) (hm : HasSum m t) :
    Tendsto (fun r ↦ (S.cut d r : ℝ)) atTop (𝓝 (d + t)) := by
  simp only [cut, Rat.cast_add, Rat.cast_sum]
  exact (S.hasSum_pay hm).tendsto_sum_nat.const_add _

def cell (d : ℚ) (r : ℕ) : Set ℝ := Ioo (S.cut d r) (S.cut d (r + 1))

/-- Open set assigned to output `i`. -/
def pool (d : ℚ) (i : ℕ) : Set ℝ := ⋃ n, S.cell d (Nat.pair i n)

theorem isOpen_pool (d i) : IsOpen (S.pool d i) := isOpen_iUnion fun _ ↦ isOpen_Ioo

variable {S} {d : ℚ} {x : ℝ} {r i : ℕ}

theorem mem_cell_bounds (hm : HasSum m t) (h : x ∈ S.cell d r) :
    x ∈ Ioo (d : ℝ) (d + t) := by
  refine ⟨?_, h.2.trans_le ((S.cut_mono d).ge_of_tendsto (S.cut_tendsto d hm) _)⟩
  simpa only [cut, Finset.range_zero, Finset.sum_empty, add_zero] using
    lt_of_le_of_lt (S.cut_mono d (Nat.zero_le r)) h.1

theorem pool_subset (hm : HasSum m t) : S.pool d i ⊆ Ioo (d : ℝ) (d + t) :=
  iUnion_subset fun _ _ ↦ mem_cell_bounds hm

theorem unique_cell {s} (hx : x ∈ S.cell d r) (hx' : x ∈ S.cell d s) : r = s := by
  rcases lt_trichotomy r s with h | h | h
  · exact ((hx.2.trans_le (S.cut_mono d h)).not_gt hx'.1).elim
  · exact h
  · exact ((hx'.2.trans_le (S.cut_mono d h)).not_gt hx.1).elim

variable (S d)

theorem disjoint_pool : Pairwise (Function.onFun Disjoint (S.pool d)) := by
  intro i j hij
  refine disjoint_left.mpr fun _ h h' ↦ ?_
  obtain ⟨_, hx⟩ := mem_iUnion.mp h
  obtain ⟨_, hx'⟩ := mem_iUnion.mp h'
  exact hij (Nat.pair_eq_pair.mp (unique_cell hx hx')).1

theorem pool_finite (hm : HasSum m t) (i) : volume (S.pool d i) ≠ ⊤ :=
  ((measure_mono (pool_subset hm)).trans_lt
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne

theorem volume_pool (hm : HasSum m t) (i) : volume.real (S.pool d i) = m i := by
  have hd : Pairwise (Function.onFun Disjoint (fun n ↦ S.cell d (Nat.pair i n))) :=
    fun _ _ h ↦ disjoint_left.mpr fun _ hx hy ↦ h (Nat.pair_eq_pair.mp (unique_cell hx hy)).2
  refine (hasSum_measureReal hd (fun _ ↦ measurableSet_Ioo) (S.pool_finite d hm i)).unique ?_
  refine (S.hasSum i).congr_fun fun n ↦ ?_
  rw [cell, Real.volume_real_Ioo, cut_step, pay_pair, Rat.cast_add,
    add_sub_cancel_left, max_eq_left (Rat.cast_nonneg.mpr (S.nonneg _ _))]

/-- Sufficiently late words get all their intervals very near the final endpoint `d + t`.
Used in the amplification proof that Omega is random. -/
theorem eventually_pool_subset (hm : HasSum m t) {U : Set ℝ} (h : U ∈ 𝓝 (d + t)) :
    ∀ᶠ i in atTop, S.pool d i ⊆ U := by
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  filter_upwards [(S.cut_tendsto d hm).eventually (lt_mem_nhds hab.1)] with i hi
  refine iUnion_subset fun n x hx ↦ hsub ⟨?_, (mem_cell_bounds hm hx).2.trans hab.2⟩
  exact (hi.trans_le (S.cut_mono d (Nat.left_le_pair i n))).trans hx.1

/-! ### Issuance -/

/-- Program issued in response to some request. -/
def assigned (p : List Bool) (i : ℕ) : Prop :=
  ∃ n, Issued (S.cut d (Nat.pair i n)) (S.cut d (Nat.pair i n + 1)) p

theorem assigned_subset {p i} (h : assigned S d p i) : cyl p ⊆ S.pool d i := by
  obtain ⟨n, hp⟩ := h
  exact fun _ hx ↦ mem_iUnion.mpr ⟨n, hp.subset hx⟩

theorem assigned_prefix_free ⦃p q i j⦄ (hp : assigned S d p i) (hq : assigned S d q j)
    (h : p <+: q) : p = q ∧ i = j := by
  obtain ⟨r, hp⟩ := hp
  obtain ⟨s, hq⟩ := hq
  obtain ⟨x, hx⟩ := cyl_nonempty q
  obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp (unique_cell (hp.subset (cyl_subset_of_prefix h hx))
    (hq.subset hx))
  exact ⟨hp.prefix_free hq h, rfl⟩

theorem assigned_region (hm : HasSum m t) (hd : 0 ≤ (d : ℝ)) (hb : d + t ≤ 1) (i) :
    region (fun p ↦ S.assigned d p i) = S.pool d i := by
  apply Subset.antisymm
  · rintro _ ⟨_, hp, hx⟩
    exact S.assigned_subset d hp hx
  · refine iUnion_subset fun n x hx ↦ ?_
    obtain ⟨hl, hr⟩ := mem_cell_bounds hm hx
    obtain ⟨p, hp, hxp⟩ := exists_issued ⟨hd.trans hl.le, hr.trans_le hb⟩ hx
    exact ⟨p, ⟨n, hp⟩, hxp⟩

end Requests

/-! ### Effectiveness; allocation and reservation -/

variable {m : ℕ → ℝ}

/-- Enumerate the masses as rational increments. -/
theorem requests (hm : Comp o (fun i ↦ lower (m i))) (hn : ∀ i, 0 ≤ m i) :
    ∃ S : Requests m, Comp o S.q := by
  obtain ⟨a, ha, ma, -, ta⟩ := hm.approx_lower
  let b i n := if n = 0 then 0 else max (a i n) 0
  have step i n : 0 ≤ b i (n + 1) - b i n := by
    rw [sub_nonneg, show b i (n + 1) = max _ 0 from ite_eq_right (Nat.succ_ne_zero _)]
    unfold b
    split
    · exact le_max_right ..
    · exact max_le_max (ma i (Nat.le_succ _)) le_rfl
  have hc : Comp o (fun i n ↦ b i (n + 1) - b i n) := by unfold b; effective
  refine ⟨⟨_, step, ?_⟩, hc⟩
  intro i
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ Rat.cast_nonneg.mpr (step i n)) _).mpr ?_
  have h : Tendsto (fun n ↦ max (a i n : ℝ) 0) atTop (𝓝 (m i)) :=
    max_eq_left (hn i) ▸ (ta i).max tendsto_const_nhds
  apply h.congr'
  filter_upwards [eventually_ne_atTop 0] with n hne
  rw [← Rat.cast_sum, Finset.sum_range_sub]
  simp only [b, hne, ↓reduceIte, sub_zero, Rat.cast_max, Rat.cast_zero]

variable {S : Requests m}

theorem Requests.comp_pay (h : Comp o S.q) : Comp o S.pay := by
  unfold pay; effective

theorem Requests.comp_cut (h : Comp o S.q) : Comp o S.cut := by
  have := comp_pay h
  unfold cut; effective

theorem Requests.comp_pool (h : Comp o S.q) : Comp o S.pool := by
  have := comp_cut h
  change Comp o (fun d i x ↦ x ∈ S.pool d i)
  simp only [pool, cell, mem_iUnion, mem_Ioo]
  effective

@[local effective] theorem comp_issued : Comp o Issued := by
  have hs : Comp o start := by unfold start; effective
  have ht : Comp o stop := by unfold stop; effective
  unfold Issued Inside
  effective

/-- Allocation for a semimeasure. The left interval of length `d` is left free. -/
theorem allocate {d : ℚ} {t : ℝ}
    (hm : Comp o (fun i ↦ lower (m i))) (hn : ∀ i, 0 ≤ m i)
    (hs : HasSum m t) (hd : 0 ≤ d) (ht : d + t ≤ 1) :
    ∃ W : PrefixMachine o, W.mass = m ∧ ∀ i, W.event i ⊆ Ioi (d : ℝ) := by
  obtain ⟨S, hS⟩ := requests hm hn
  have he : Comp o (S.assigned d) := by
    have hc := Requests.comp_cut hS
    unfold Requests.assigned; effective
  let W : PrefixMachine o := ⟨_, he, S.assigned_prefix_free d⟩
  have ev (i) : W.event i = S.pool d i :=
    S.assigned_region d hs (Rat.cast_nonneg.mpr hd) ht i
  refine ⟨W, funext fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [W.mass_eq i, ev, S.volume_pool d hs]
  · rw [ev]; exact (Requests.pool_subset hs).trans Ioo_subset_Ioi_self

/-- Any uniformly left-c.e. semimeasure is a machine's output law. -/
theorem realize {t : ℝ}
    (hm : Comp o (fun i ↦ lower (m i))) (hn : ∀ i, 0 ≤ m i)
    (hs : HasSum m t) (ht : t ≤ 1) :
    ∃ W : PrefixMachine o, W.mass = m := by
  obtain ⟨W, e, -⟩ := allocate hm hn hs le_rfl (by rwa [Rat.cast_zero, zero_add])
  exact ⟨W, e⟩

/-- Realize prescribed masses plus the contribution of a reserved simulation prefix. -/
theorem reserve (U : PrefixMachine o) (k : ℕ) {t : ℝ}
    (hm : Comp o (fun i ↦ lower (m i))) (hn : ∀ i, 0 ≤ m i)
    (hs : HasSum m t) (ht : 2⁻¹ ^ k + t ≤ 1) :
    ∃ V : PrefixMachine o, V.Simulates U (List.replicate k false) ∧
      ∀ i, V.mass i = 2⁻¹ ^ k * U.mass i + m i := by
  let c := List.replicate k false
  let d := (2⁻¹ : ℚ) ^ k
  have hcast : (d : ℝ) = 2⁻¹ ^ k := by simp [d]
  obtain ⟨W, e, free⟩ := allocate hm hn hs (show 0 ≤ d by unfold d; positivity) (by rwa [hcast])
  have hw : weight c = 2⁻¹ ^ k := by rw [weight, List.length_replicate]
  rw [← hw, ← e]
  apply W.addSimulation
  intro p i hp h
  have : ∃ x ∈ cyl c, x ∈ cyl p := by
    rcases h with h | h
    · obtain ⟨x, hx⟩ := cyl_nonempty p
      exact ⟨x, cyl_subset_of_prefix h hx, hx⟩
    · obtain ⟨x, hx⟩ := cyl_nonempty c
      exact ⟨x, hx, cyl_subset_of_prefix h hx⟩
  obtain ⟨x, hx, hx'⟩ := this
  rw [cyl_replicate, ← hcast] at hx
  exact hx.2.not_gt (free i ⟨p, hp, hx'⟩)

theorem dyadic_pos (k : ℕ) : 0 < (2⁻¹ : ℝ) ^ k :=
  pow_pos (inv_pos.mpr zero_lt_two) _

theorem dyadic_tendsto : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr zero_lt_two).le
    (inv_lt_one_of_one_lt₀ one_lt_two)

/-! ## Reservation criteria

We use essentially the manuscript's deficit argument: domination of the remaining mass
lets us subtract a small positive multiple of a universal machine's law and still have
left-c.e. weights. We then reserve a prefix and realize the residual weights.

For Ω we use a scalar residual criterion: given Ω = x and target y, one can ask if y − d x
is left c.e. for some positive left-c.e. d. This already rules out y being computable (otherwise
x is also right c.e.). Thus if y is supposed to be a probability, it must be strictly between
0 and 1, and we can choose d sufficiently small and dyadic to make room for the prefix.
Likewise in the vector argument the total mass cannot be computable, so we only need to
assume total mass *at most* one.
-/

/-- Effective residual weights via domination of remainders. -/
theorem residual {α : Type} [Rep α] {x y : α → ℝ} {a b : α → ℕ → ℝ} {c d : ℝ}
    (ha : Comp o a) (hb : Comp o (fun i n ↦ lower (b i n)))
    (hta : ∀ i, Tendsto (a i) atTop (𝓝 (x i))) (htb : ∀ i, Tendsto (b i) atTop (𝓝 (y i)))
    (hle : ∀ i n, a i n ≤ x i)
    (h : ∀ᶠ n in atTop, ∀ i, c * (x i - a i n) ≤ y i - b i n) (hd : Comp o d) (hdc : d ≤ c) :
    Comp o (fun i ↦ lower (y i - d * x i)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  apply Comp.lower_of_tendsto (s := fun i n ↦ b i (n + N) - d * a i (n + N))
  · effective
  · intro i n
    rw [le_sub_comm, sub_sub_eq_add_sub, add_sub_right_comm, ← sub_le_iff_le_add, ← mul_sub]
    exact (mul_le_mul_of_nonneg_right hdc (sub_nonneg.mpr (hle _ _))).trans
      (hN _ (Nat.le_add_left ..) i)
  · intro i
    exact ((htb i).sub ((hta i).const_mul _)).comp (tendsto_add_atTop_nat N)

variable {x y : ℝ}

theorem residual' {a b : ℕ → ℝ} {c d : ℝ}
    (ha : Comp o a) (hb : Comp o (fun n ↦ lower (b n)))
    (hta : Tendsto a atTop (𝓝 x)) (htb : Tendsto b atTop (𝓝 y))
    (hle : ∀ n, a n ≤ x)
    (h : ∀ᶠ n in atTop, c * (x - a n) ≤ y - b n) (hd : Comp o d) (hdc : d ≤ c) :
    Comp o (lower (y - d * x)) :=
  (residual ha.const hb.const (fun _ ↦ hta) (fun _ ↦ htb) (fun _ ↦ hle)
    (h.mono (fun _ hn _ ↦ hn)) hd hdc).app Comp.orcl

theorem residual_not_comp (hx : IsOmega o x) {d : ℝ} (hd : 0 < d) (h : Comp o (lower d))
    (h' : Comp o (lower (y - d * x))) : ¬ Comp o y := by
  intro hy
  apply hx.not_comp
  apply Comp.of_cuts' hx.comp_lower
  have hx0 := hx.mem_Ioo.1.le
  have eq : x = (y - (y - d * x)) / d := by
    rw [sub_sub_cancel, eq_div_iff hd.ne', mul_comm]
  rw [eq]
  effective
  · intro; rw [sub_sub_cancel]; exact mul_nonneg hd.le hx0
  · exact fun _ ↦ hd

theorem omega_reserve (hx : IsOmega o x) {k : ℕ}
    (h : Comp o (lower (y - 2⁻¹ ^ k * x))) (hp : 0 ≤ y - 2⁻¹ ^ k * x)
    (ht : 2⁻¹ ^ k + (y - 2⁻¹ ^ k * x) ≤ 1) : IsOmega o y := by
  obtain ⟨U, hu, rfl⟩ := hx
  let r := y - 2⁻¹ ^ k * U.prob
  let m (i : ℕ) := if i = 0 then r else 0
  have hs : HasSum m r := hasSum_ite_eq 0 r
  change Comp o (lower r) at h
  have hm : Comp o (fun i ↦ lower (m i)) := by
    simp only [m, apply_ite lower]
    effective
  obtain ⟨V, sim, hv⟩ := reserve U k hm (fun _ ↦ ite_nonneg hp le_rfl) hs ht
  refine ⟨V, sim.universal hu, ?_⟩
  exact (V.hasSum.unique (((U.hasSum.mul_left _).add hs).congr_fun hv)).trans
    (add_sub_cancel _ _)

theorem comp_dyadic (k : ℕ) : Comp o ((2⁻¹ : ℝ) ^ k) := by
  effective; intro; exact two_ne_zero

/-- Room to reserve: pass to a suitably small dyadic at the expense of adding an
extra left-c.e. contribution. -/
theorem slack (hx : IsOmega o x) {d : ℝ} (hd : 0 < d) (h : Comp o (lower d))
    (h' : Comp o (lower (y - d * x))) (hy : y ∈ Icc 0 1) :
    ∃ k : ℕ, 2⁻¹ ^ k ≤ d ∧ 0 ≤ y - 2⁻¹ ^ k * x ∧ 2⁻¹ ^ k + (y - 2⁻¹ ^ k * x) ≤ 1 := by
  have hnc := residual_not_comp hx hd h h'
  have h0 : 0 < y := hy.1.lt_of_ne (by rintro rfl; exact hnc (by effective))
  have h1 : y < 1 := hy.2.lt_of_ne (by rintro rfl; exact hnc (by effective))
  have t := (dyadic_tendsto.mul_const x).const_sub y
  rw [zero_mul, sub_zero] at t
  have t' := dyadic_tendsto.add t
  rw [zero_add] at t'
  obtain ⟨k, hk, hp, ht⟩ := ((dyadic_tendsto.eventually (gt_mem_nhds hd)).and
    ((t.eventually (lt_mem_nhds h0)).and (t'.eventually (gt_mem_nhds h1)))).exists
  exact ⟨k, hk.le, hp.le, ht.le⟩

theorem residual_dyadic {α : Type} [Rep α] {m n : α → ℝ} {d : ℝ} {k : ℕ}
    (hm : Comp o (fun i ↦ lower (m i))) (hp : ∀ i, 0 ≤ m i)
    (h : Comp o (lower d)) (h' : Comp o (fun i ↦ lower (n i - d * m i)))
    (hk : 2⁻¹ ^ k ≤ d) :
    Comp o (fun i ↦ lower (n i - 2⁻¹ ^ k * m i)) := by
  have := comp_dyadic (o := o) k
  have eq i : n i - 2⁻¹ ^ k * m i = n i - d * m i + (d - 2⁻¹ ^ k) * m i := by
    rw [sub_mul, ← add_sub_assoc, sub_add_cancel]
  simp only [eq]
  effective
  · intro; exact sub_nonneg.mpr hk
  · exact hp

end Codes

namespace IsOmega

variable {x y : ℝ}

/-- Transfer the reserved prefix from any Omega number, provided a residual is left-c.e.
The conditions imply automatically that y lies in the strict interior of the interval. -/
theorem of_residual (hx : IsOmega o x) (d : ℝ) (hd : 0 < d) (h : Comp o (lower d))
    (h' : Comp o (lower (y - d * x))) (hy : y ∈ Icc 0 1) : IsOmega o y := by
  obtain ⟨k, hk, hp, ht⟩ := slack hx hd h h' hy
  apply omega_reserve hx _ hp ht
  exact (residual_dyadic hx.comp_lower.const (fun _ ↦ hx.mem_Ioo.1.le)
    h h'.const hk).app Comp.orcl

/-- Domination of the remaining halting weight. -/
theorem of_remainder (hx : IsOmega o x) (a b : ℕ → ℝ)
    (ha : Comp o a) (hb : Comp o (fun n ↦ lower (b n)))
    (hta : Tendsto a atTop (𝓝 x)) (htb : Tendsto b atTop (𝓝 y))
    (hle : ∀ n, a n ≤ x)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * (x - a n) ≤ y - b n)
    (hy : y ∈ Icc 0 1) : IsOmega o y := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, hd, hdc⟩ := exists_rat_btwn hc
  exact hx.of_residual _ hd (by effective)
    (residual' ha hb hta htb hle h (by effective) hdc.le) hy

end IsOmega

/-- Reserve a universal simulation given left-c.e. nonnegative residual weights. -/
theorem IsUniversalLaw.of_residual {m m' : ℕ → ℝ} (hm : IsUniversalLaw o m)
    (d : ℝ) (hd : 0 < d) (h : Comp o (lower d))
    (h' : Comp o (fun i ↦ lower (m' i - d * m i))) (hp : ∀ i, d * m i ≤ m' i)
    (hs : ∃ t ≤ 1, HasSum m' t) : IsUniversalLaw o m' := by
  obtain ⟨U, hu, rfl⟩ := hm
  obtain ⟨t, ht, hs⟩ := hs
  have t0 : 0 ≤ t := hasSum_le (fun i ↦
    (mul_nonneg hd.le (U.mass_nonneg i)).trans (hp i)) hasSum_zero hs
  have hr :=
    Comp.lower_of_hasSum' (hs.sub (U.hasSum.mul_left _)) h' (fun i ↦ sub_nonneg.mpr (hp i))
  obtain ⟨k, hk, -, ht'⟩ := slack ⟨U, hu, rfl⟩ hd h hr ⟨t0, ht⟩
  have hc := residual_dyadic (lower_mass U) U.mass_nonneg h h' hk
  have hn i := sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hk (U.mass_nonneg i)).trans (hp i))
  obtain ⟨V, sim, hv⟩ := reserve U k hc hn (hs.sub (U.hasSum.mul_left _)) ht'
  exact ⟨V, sim.universal hu, funext fun i ↦ (hv i).trans (add_sub_cancel _ _)⟩

namespace Codes

variable {m : ℕ → ℝ} {t : ℝ}

theorem reserved_prefix (U : PrefixMachine o) (hu : U.Universal)
    (hs : HasSum m t) (ht : t ≤ 1)
    (a b : ℕ → ℕ → ℝ) (ha : Comp o a) (hb : Comp o (fun i n ↦ lower (b i n)))
    (hta : ∀ i, Tendsto (a i) atTop (𝓝 (U.mass i))) (htb : ∀ i, Tendsto (b i) atTop (𝓝 (m i)))
    (hle : ∀ i n, a i n ≤ U.mass i)
    {c : ℝ} (hc : 0 < c) (hm : ∀ i, c * U.mass i ≤ m i)
    (h : ∀ i n, c * (U.mass i - a i n) ≤ m i - b i n) :
    IsUniversalLaw o m := by
  obtain ⟨d, hd, hdc⟩ := exists_rat_btwn hc
  have hr := residual ha hb hta htb hle (.of_forall fun n i ↦ h i n) (by effective) hdc.le
  exact IsUniversalLaw.of_residual ⟨U, hu, rfl⟩ _ hd (by effective) hr
    (fun i ↦ (mul_le_mul_of_nonneg_right hdc.le (U.mass_nonneg i)).trans (hm i)) ⟨t, ht, hs⟩

end Codes

theorem exists_isUniversalLaw (o : Oracle) : ∃ m, IsUniversalLaw o m := by
  obtain ⟨_, U, hu, -⟩ := exists_isOmega o
  exact ⟨_, U, hu, rfl⟩

namespace IsUniversalLaw

variable {m r : ℕ → ℝ}

theorem nonneg (hm : IsUniversalLaw o m) (i : ℕ) : 0 ≤ m i := by
  obtain ⟨U, -, rfl⟩ := hm
  exact U.mass_nonneg i

theorem hasSum (hm : IsUniversalLaw o m) : ∃ t ≤ 1, HasSum m t := by
  obtain ⟨U, -, rfl⟩ := hm
  exact ⟨_, U.prob_le_one, U.hasSum⟩

theorem comp_lower (hm : IsUniversalLaw o m) : Comp o (fun i ↦ lower (m i)) := by
  obtain ⟨U, -, rfl⟩ := hm
  exact lower_mass U

/-- Multiplicative domination by a universal machine, with left-c.e. remainder. -/
theorem allowance (hm : IsUniversalLaw o m) (hr : Comp o (fun i ↦ lower (r i)))
    (hn : ∀ i, 0 ≤ r i) (hs : Summable r) :
    ∃ d : ℚ, 0 < d ∧ (∀ i, d * r i ≤ m i) ∧ Comp o (fun i ↦ lower (m i - d * r i)) := by
  obtain ⟨U, hu, rfl⟩ := hm
  -- Scale down and realize r.
  have ht := dyadic_tendsto.mul_const (∑' i, r i)
  rw [zero_mul] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  have hp := dyadic_pos k
  have : Comp o (fun i ↦ lower (2⁻¹ ^ k * r i)) := by
    have := comp_dyadic (o := o) k
    effective
    · exact fun _ ↦ hp.le
    · exact hn
  obtain ⟨V, hv⟩ := realize this (fun i ↦ mul_nonneg hp.le (hn i))
    (hs.hasSum.mul_left _) hk.le
  -- Prefix simulation; all remaining programs give the desired residual masses.
  obtain ⟨p, sim⟩ := hu V
  let d := (2⁻¹ : ℚ) ^ p.length * 2⁻¹ ^ k
  have eq (i) : d * r i = weight p * V.mass i := by
    rw [hv]
    dsimp only
    rw [weight, ← mul_assoc]
    simp only [d, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
  refine ⟨d, by unfold d; positivity, fun i ↦ eq i ▸ sim.bound i, ?_⟩
  simp only [eq]
  classical
  apply lower_weights sim.residual
  have := U.enumerable
  simp only [List.prefix_iff_eq_take]
  effective

/-- Each single-word probability of a universal output law is itself Omega. Take a reference
Omega, allocate a multiple of its entire weight to the given word, and use simulation then
reserved-prefix transfer for numbers on the resulting remainder. -/
theorem mass_isOmega (hm : IsUniversalLaw o m) (i : ℕ) : IsOmega o (m i) := by
  obtain ⟨x, hx⟩ := exists_isOmega o
  let r j := if j = i then x else 0
  have hr : Comp o (fun j ↦ lower (r j)) := by
    have := hx.comp_lower
    simp only [r, apply_ite lower]
    effective
  obtain ⟨d, hd, -, h⟩ := hm.allowance hr (fun _ ↦ ite_nonneg hx.mem_Ioo.1.le le_rfl)
    (hasSum_ite_eq ..).summable
  refine hx.of_residual d (Rat.cast_pos.mpr hd) (by effective) ?_ ⟨hm.nonneg i, ?_⟩
  · rw [← show r i = x from ite_eq_left rfl]
    exact h.app (by effective)
  · obtain ⟨_, ht, hs⟩ := hm.hasSum
    exact (le_hasSum hs i (fun j _ ↦ hm.nonneg j)).trans ht

end IsUniversalLaw

/-! ## Change of oracle -/

variable {p : Oracle}

namespace PrefixMachine

def mono (U : PrefixMachine o) (ho : Comp p o) : PrefixMachine p :=
  ⟨U.outputs, U.enumerable.mono ho, U.prefix_free⟩

theorem Universal.congr_oracle {U : PrefixMachine o} (hu : U.Universal)
    (ho : Comp p o) (hp : Comp o p) :
    (U.mono ho).Universal :=
  fun V ↦ hu (V.mono hp)

end PrefixMachine

theorem IsOmega.congr_oracle {x : ℝ} (hx : IsOmega o x) (ho : Comp p o) (hp : Comp o p) :
    IsOmega p x := by
  obtain ⟨_, hu, rfl⟩ := hx
  exact ⟨_, hu.congr_oracle ho hp, rfl⟩

theorem IsUniversalLaw.congr_oracle {m : ℕ → ℝ} (hm : IsUniversalLaw o m)
    (ho : Comp p o) (hp : Comp o p) : IsUniversalLaw p m := by
  obtain ⟨_, hu, rfl⟩ := hm
  exact ⟨_, hu.congr_oracle ho hp, rfl⟩

end OAI.MathematicalPhysics.NewtonianGravity.Four
