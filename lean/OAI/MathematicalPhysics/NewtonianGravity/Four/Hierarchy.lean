module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Measure

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

public section

section

variable {o o' : Oracle} {α β : Type} [Rep α] [Rep β] {p q : α → Prop} {n m : ℕ}

/-! ## Change the domain, oracle, or level -/

theorem EffS.comp {f : β → α} (hp : EffS o n p) (hf : Comp o f) :
    EffS o n (fun x => p (f x)) := by
  induction n generalizing α β with
  | zero => exact effS_zero.mpr ((effS_zero.mp hp).comp hf)
  | succ n ih =>
    obtain ⟨r, hr, h⟩ := effS_succ'.mp hp
    exact effS_succ'.mpr
      ⟨fun z => r (f z.1, z.2), ih hr (by effective), fun x => h (f x)⟩

theorem EffP.comp {f : β → α} (hp : EffP o n p) (hf : Comp o f) :
    EffP o n (fun x => p (f x)) :=
  hp.not.comp hf

theorem EffS.oracle_mono (hp : EffS o n p) (ho : Comp o' o) : EffS o' n p := by
  induction n generalizing α with
  | zero => exact effS_zero.mpr ((effS_zero.mp hp).mono ho)
  | succ n ih =>
    obtain ⟨r, hr, h⟩ := effS_succ'.mp hp
    exact effS_succ'.mpr ⟨r, ih hr, h⟩

theorem EffP.oracle_mono (hp : EffP o n p) (ho : Comp o' o) : EffP o' n p :=
  hp.not.oracle_mono ho

theorem EffS.toP (hp : EffS o n p) : EffP o (n + 1) p :=
  effP_succ.mpr ⟨_, hp.comp Comp.prod_fst, fun _ => (forall_const _).symm⟩

theorem EffP.toS (hp : EffP o n p) : EffS o (n + 1) p :=
  effS_succ.mpr ⟨_, hp.comp Comp.prod_fst, fun _ => (exists_const _).symm⟩

section

variable [Based α] [EffReg α]

theorem EffS.step (hp : EffS o n p) : EffS o (n + 1) p := by
  induction n generalizing α with
  | zero =>
    obtain ⟨r, hr, h⟩ := EffReg.shrink (effS_zero.mp hp).const
    exact effS_succ'.mpr
      ⟨fun z => r 0 z.2 z.1, effS_zero.mpr (by effective), h 0⟩
  | succ n ih =>
    obtain ⟨r, hr, h⟩ := effS_succ'.mp hp
    exact effS_succ'.mpr ⟨r, ih hr, h⟩

theorem EffP.step (hp : EffP o n p) : EffP o (n + 1) p :=
  hp.not.step

theorem EffS.mono (hp : EffS o n p) (h : n ≤ m) : EffS o m p := by
  induction h with
  | refl => exact hp
  | step _ ih => exact ih.step

theorem EffP.mono (hp : EffP o n p) (h : n ≤ m) : EffP o m p :=
  hp.not.mono h

theorem EffS.of_comp (hp : Comp o p) : EffS o n p :=
  (effS_zero.mpr hp).mono n.zero_le

theorem EffP.of_comp (hp : Comp o (fun x => ¬ p x)) : EffP o n p :=
  EffS.of_comp hp

end

theorem EffS.of_ans (hp : Comp o (fun x => ans (p x))) : EffS o n p := by
  induction n generalizing p with
  | zero => exact effS_zero.mpr hp.of_ans
  | succ n ih => exact EffP.toS (ih hp.ans_not)

theorem EffP.of_ans (hp : Comp o (fun x => ans (p x))) : EffP o n p :=
  EffS.of_ans hp.ans_not

/-! ## Quantifiers -/

variable {ι : Type} [Rep ι] [Disc ι]

section

variable {r : α × ι → Prop}

theorem EffP.exists' (hr : EffP o n r) : EffS o (n + 1) (fun x => ∃ i, r (x, i)) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    simp only [IsEmpty.exists_iff]
    exact EffS.of_ans (by effective)
  | inr h =>
    obtain ⟨i₀⟩ := h
    let d (k : ℕ) : ι := (Disc.decode k).getD i₀
    have hd : Comp o d := by unfold d; effective
    have hsurj : Function.Surjective d :=
      fun i => ⟨Disc.encode i, by unfold d; rw [Disc.decode_encode]; rfl⟩
    exact effS_succ.mpr
      ⟨fun z => r (z.1, d z.2), hr.comp (by effective), fun _ => hsurj.exists⟩

theorem EffS.exists' (hr : EffS o n r) : EffS o n (fun x => ∃ i, r (x, i)) := by
  cases n with
  | zero =>
    have hr' : Comp o r := effS_zero.mp hr
    exact effS_zero.mpr (by effective)
  | succ n =>
    obtain ⟨s, hs, h⟩ := effS_succ.mp hr
    have hs' : EffP o n (fun z : α × ι × ℕ => s ((z.1, z.2.1), z.2.2)) :=
      hs.comp (by effective)
    exact hs'.exists'.congr fun x =>
      Prod.exists.trans (exists_congr fun i => (h (x, i)).symm)

theorem EffS.forall' (hr : EffS o n r) : EffP o (n + 1) (fun x => ∀ i, r (x, i)) :=
  hr.not.exists'.congr fun _ => not_forall.symm

theorem EffP.forall' (hr : EffP o n r) : EffP o n (fun x => ∀ i, r (x, i)) :=
  hr.not.exists'.congr fun _ => not_forall.symm

end

section

variable {r : α → ι → Prop}

theorem EffS.exists (hr : EffS o n (fun z : α × ι => r z.1 z.2)) :
    EffS o n (fun x => ∃ i, r x i) :=
  hr.exists'

theorem EffP.exists (hr : EffP o n (fun z : α × ι => r z.1 z.2)) :
    EffS o (n + 1) (fun x => ∃ i, r x i) :=
  hr.exists'

theorem EffP.forall (hr : EffP o n (fun z : α × ι => r z.1 z.2)) :
    EffP o n (fun x => ∀ i, r x i) :=
  hr.forall'

theorem EffS.forall (hr : EffS o n (fun z : α × ι => r z.1 z.2)) :
    EffP o (n + 1) (fun x => ∀ i, r x i) :=
  hr.forall'

end

/-! ## Finite intersections and unions -/

private theorem and_or_aux (hp : EffS o n p) (hq : EffS o n q) :
    EffS o n (fun x => p x ∧ q x) ∧ EffS o n (fun x => p x ∨ q x) := by
  induction n generalizing α with
  | zero =>
    rw [effS_zero] at hp hq
    exact ⟨effS_zero.mpr (hp.and hq), effS_zero.mpr (hp.or hq)⟩
  | succ n ih =>
    obtain ⟨r, hr, hp⟩ := effS_succ.mp hp
    obtain ⟨s, hs, hq⟩ := effS_succ.mp hq
    constructor
    · have h : EffP o n (fun z : α × ℕ × ℕ => r (z.1, z.2.1) ∧ s (z.1, z.2.2)) :=
        (ih (hr.not.comp (f := fun z : α × ℕ × ℕ => (z.1, z.2.1)) (by effective))
          (hs.not.comp (f := fun z => (z.1, z.2.2)) (by effective))).2.congr
            fun _ => not_and_or.symm
      exact h.exists'.congr fun x => by
        rw [hp, hq, Prod.exists, exists_and_exists_comm]
    · have h : EffP o n (fun z => r z ∨ s z) :=
        (ih hr.not hs.not).1.congr fun _ => not_or.symm
      exact h.exists'.congr fun x => by rw [hp, hq, exists_or]

theorem EffS.and (hp : EffS o n p) (hq : EffS o n q) : EffS o n (fun x => p x ∧ q x) :=
  (and_or_aux hp hq).1

theorem EffS.or (hp : EffS o n p) (hq : EffS o n q) : EffS o n (fun x => p x ∨ q x) :=
  (and_or_aux hp hq).2

theorem EffP.and (hp : EffP o n p) (hq : EffP o n q) : EffP o n (fun x => p x ∧ q x) :=
  (hp.not.or hq.not).congr fun _ => not_and_or.symm

theorem EffP.or (hp : EffP o n p) (hq : EffP o n q) : EffP o n (fun x => p x ∨ q x) :=
  (hp.not.and hq.not).congr fun _ => not_or.symm

theorem EffS.imp (hp : EffS o n p) (hq : EffP o n q) : EffP o n (fun x => p x → q x) :=
  (hp.not.or hq).congr fun _ => imp_iff_not_or.symm

theorem EffP.imp (hp : EffP o n p) (hq : EffS o n q) : EffS o n (fun x => p x → q x) :=
  (hp.not.or hq).congr fun _ => imp_iff_not_or.symm

section

variable {l : α → List ι} {r : α → ι → Prop}

theorem EffP.list_forall (hr : EffP o n (fun z : α × ι => r z.1 z.2)) (hl : Comp o l) :
    EffP o n (fun x => ∀ i ∈ l x, r x i) := by
  apply EffP.forall
  exact EffS.imp (EffS.of_ans (by effective)) hr

theorem EffS.list_exists (hr : EffS o n (fun z : α × ι => r z.1 z.2)) (hl : Comp o l) :
    EffS o n (fun x => ∃ i ∈ l x, r x i) := by
  apply EffS.exists
  exact EffS.and (EffS.of_ans (by effective)) hr

private theorem collect_witnesses {I : Type} (u : List I) (s : I → ℕ → Prop) :
    (∀ i ∈ u, ∃ k, s i k) ↔ ∃ t : List ℕ, ∀ i ∈ u, ∃ k ∈ t, s i k := by
  constructor
  · intro h
    choose! f hf using h
    exact ⟨u.map f, fun i hi => ⟨_, List.mem_map_of_mem hi, hf i hi⟩⟩
  · rintro ⟨_, h⟩ i hi
    obtain ⟨k, _, hk⟩ := h i hi
    exact ⟨k, hk⟩

theorem EffS.list_forall (hr : EffS o n (fun z : α × ι => r z.1 z.2)) (hl : Comp o l) :
    EffS o n (fun x => ∀ i ∈ l x, r x i) := by
  induction n generalizing α ι with
  | zero =>
    exact effS_zero.mpr (hl.list_forall (Comp.curry (effS_zero.mp hr)))
  | succ n ih =>
    obtain ⟨s, hs, h⟩ := effS_succ.mp hr
    have h₁ : EffP o n
        (fun z : (α × List ℕ) × ι => ∃ k ∈ z.1.2, s ((z.1.1, z.2), k)) := by
      simp only [EffP, not_exists, not_and]
      apply ih
      · exact hs.not.comp (by effective)
      · effective
    have h₂ : EffP o n (fun z : α × List ℕ => ∀ i ∈ l z.1, ∃ k ∈ z.2, s ((z.1, i), k)) :=
      EffP.list_forall h₁ (hl.comp Comp.prod_fst)
    refine h₂.exists'.congr fun x => Iff.symm ?_
    exact (forall_congr' fun i => forall_congr' fun _ => h (x, i)).trans
      (collect_witnesses _ _)

theorem EffP.list_exists (hr : EffP o n (fun z : α × ι => r z.1 z.2)) (hl : Comp o l) :
    EffP o n (fun x => ∃ i ∈ l x, r x i) := by
  simp only [EffP, not_exists, not_and]
  exact EffS.list_forall hr.not hl

end

section

variable {k : α → ℕ} {r : α → ℕ → Prop}

theorem EffS.forall_lt (hr : EffS o n (fun z : α × ℕ => r z.1 z.2)) (hk : Comp o k) :
    EffS o n (fun x => ∀ i < k x, r x i) := by
  simp only [← List.mem_range]
  exact EffS.list_forall hr (Comp.list_range.comp hk)

theorem EffP.exists_lt (hr : EffP o n (fun z : α × ℕ => r z.1 z.2)) (hk : Comp o k) :
    EffP o n (fun x => ∃ i < k x, r x i) := by
  simp only [← List.mem_range]
  exact EffP.list_exists hr (Comp.list_range.comp hk)

theorem EffS.forall_le (hr : EffS o n (fun z : α × ℕ => r z.1 z.2)) (hk : Comp o k) :
    EffS o n (fun x => ∀ i ≤ k x, r x i) := by
  simp only [← Nat.lt_succ_iff]
  exact EffS.forall_lt hr (Comp.succ.comp hk)

theorem EffP.exists_le (hr : EffP o n (fun z : α × ℕ => r z.1 z.2)) (hk : Comp o k) :
    EffP o n (fun x => ∃ i ≤ k x, r x i) := by
  simp only [← Nat.lt_succ_iff]
  exact EffP.exists_lt hr (Comp.succ.comp hk)

end

/-! ## Jumps -/

section

variable [Based α] [EffReg α]

/-- Lower the oracle by raising the level. In the base case, separate the observations
from their indices, to apply the discrete result (`Comp.post_jump`). -/
theorem EffS.jumpless (hp : EffS (jump o) n p) : EffS o (n + 1) p := by
  induction n generalizing α with
  | zero =>
    obtain ⟨q, hq, h⟩ := (effS_zero.mp hp).decomp_obs
    have hq' : EffS o 1 q := by
      obtain ⟨r, hr, h'⟩ := hq.post_jump
      exact effS_succ'.mpr ⟨_, effS_zero.mpr hr.uncurry, h'⟩
    refine EffS.congr ?_ fun x => (h x).symm
    apply EffS.exists
    exact (hq'.comp Comp.prod_snd).and (EffS.of_comp (by effective))
  | succ n ih =>
    obtain ⟨r, hr, h⟩ := effS_succ'.mp hp
    exact effS_succ'.mpr ⟨r, ih hr, h⟩

theorem EffP.jumpless (hp : EffP (jump o) n p) : EffP o (n + 1) p :=
  hp.not.jumpless

theorem EffS.iterJumpless (hp : EffS (iterJump o m) n p) : EffS o (m + n) p := by
  induction m generalizing n with
  | zero => simpa only [iterJump_zero, Nat.zero_add] using hp
  | succ m ih =>
    rw [Nat.succ_add]
    rw [iterJump_succ] at hp
    exact ih hp.jumpless

theorem EffP.iterJumpless (hp : EffP (iterJump o m) n p) : EffP o (m + n) p :=
  hp.not.iterJumpless

theorem EffS.of_iterJump (hp : Comp (iterJump o n) p) : EffS o n p :=
  (effS_zero.mpr hp).iterJumpless

end

/-- Post's theorem in the discrete case. -/
theorem effS_disc [Disc α] : EffS o n p ↔ Comp (iterJump o n) p := by
  constructor
  · induction n generalizing α with
    | zero => exact effS_zero.mp
    | succ n ih =>
      intro hp
      obtain ⟨r, hr, h⟩ := effS_succ'.mp hp
      rw [iterJump_succ]
      refine Comp.congr_iff ?_ fun x => (h x).symm
      exact Comp.ex (Comp.curry (ih hr).jump_not)
  · let : Based α := Based.ofDisc
    exact EffS.of_iterJump

end

open MeasureTheory
open scoped ENNReal

variable {α : Type} [Rep α] [TopologicalSpace α] [TopRep α] [MeasurableSpace α]
  [OpensMeasurableSpace α] {μ : Measure α}
  {o : Oracle} {n : ℕ}
  {ι : Type} [Rep ι] [Disc ι]

/-! ## Measurability -/

theorem EffS.measurableSet {p : α → Prop} (hp : EffS o n p) : MeasurableSet {x | p x} := by
  induction n generalizing p with
  | zero => exact (effS_zero.mp hp).isOpen_pred.measurableSet
  | succ n ih =>
    obtain ⟨q, hq, e⟩ := effS_succ'.mp hp
    simp only [e, Set.ofPred_exists]
    refine MeasurableSet.iUnion fun i => ?_
    have h : EffS o n (fun x => q (x, i)) := hq.comp (by effective)
    exact (ih h).compl

theorem EffP.measurableSet {p : α → Prop} (hp : EffP o n p) : MeasurableSet {x | p x} :=
  MeasurableSet.of_compl hp.not.measurableSet

/-! ## Measures -/

section Finite

variable [IsFiniteMeasure μ] {p : α × ι → Prop}

private theorem upper_aux (hp : EffP o n p) (hm : Comp o (μ Set.univ))
    (hl : Comp (iterJump o n) (fun i => lower (μ {x | ¬ p (x, i)}))) :
    Comp (iterJump o n) (fun i => upper (μ {x | p (x, i)})) := by
  have e (i) : μ {x | p (x, i)} = μ Set.univ - μ {x | ¬ p (x, i)} := by
    have hi : EffP o n (fun x => p (x, i)) := hp.comp (by effective)
    change _ = _ - μ ({x | p (x, i)}ᶜ)
    rw [← measure_compl hi.measurableSet.compl (measure_ne_top _ _), compl_compl]
  simp only [e]
  exact EffENNReal.upper_sub (CutRep.comp_upper.comp (hm.toIterJump n).const) hl
    (fun _ => .inl (measure_ne_top _ _))

/-- Uniform lower semicomputability at the nth jump for measures of Σ events
(level n + 1). -/
theorem EffS.lower_measure (hp : EffS o n p) (hμ : Comp o μ) (hm : Comp o (μ Set.univ)) :
    Comp (iterJump o n) (fun i => lower (μ {x | p (x, i)})) := by
  induction n generalizing ι with
  | zero =>
    rw [effS_zero] at hp
    rw [iterJump_zero]
    effective
  | succ n ih =>
    obtain ⟨q, hq, he⟩ := effS_succ.mp hp
    -- Take increasing finite unions; the measures have upper approximations.
    have hq' : EffP o n (fun z : α × ι × ℕ => ∃ k ≤ z.2.2, q ((z.1, z.2.1), k)) :=
      EffP.exists_le (hq.comp (by effective)) (by effective)
    have hu := upper_aux hq' hm (ih hq'.not)
    have e (i : ι) : μ {x | p (x, i)} = ⨆ k, μ {x | ∃ j ≤ k, q ((x, i), j)} := by
      simp only [he, Set.ofPred_exists, Set.ofPred_and]
      rw [measure_iUnion_eq_iSup_accumulate]
      refine iSup_congr fun k => congrArg μ ?_
      refine Set.ext fun x => ?_
      simp only [Set.accumulate_def, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
        exists_prop]
    simp only [e, iterJump_succ]
    exact EffENNReal.lower_iSup (Comp.curry (CutRep.comp_lower.comp hu.of_upper_jump))

theorem EffP.upper_measure (hp : EffP o n p) (hμ : Comp o μ) (hm : Comp o (μ Set.univ)) :
    Comp (iterJump o n) (fun i => upper (μ {x | p (x, i)})) :=
  upper_aux hp hm (hp.not.lower_measure hμ hm)

end Finite

section Probability

variable [IsProbabilityMeasure μ] {p : α × ι → Prop} {q : α → Prop}

theorem EffS.lower_prob (hp : EffS o n p) (hμ : Comp o μ) :
    Comp (iterJump o n) (fun i => lower (μ.real {x | p (x, i)})) :=
  EffENNReal.lower_toReal (hp.lower_measure hμ (by rw [measure_univ]; effective))
    (fun _ => measure_ne_top _ _)

theorem EffS.prob (hp : EffS o n p) (hμ : Comp o μ) :
    Comp (iterJump o (n + 1)) (fun i => μ.real {x | p (x, i)}) :=
  (hp.lower_prob hμ).of_lower_jump

theorem EffS.lower_prob' (hq : EffS o n q) (hμ : Comp o μ) :
    Comp (iterJump o n) (lower (μ.real {x | q x})) :=
  ((hq.comp Comp.prod_fst).lower_prob hμ).app (Comp.nat_val 0)

theorem EffS.prob' (hq : EffS o n q) (hμ : Comp o μ) :
    Comp (iterJump o (n + 1)) (μ.real {x | q x}) :=
  (hq.lower_prob' hμ).of_lower_jump'

theorem EffP.upper_prob (hp : EffP o n p) (hμ : Comp o μ) :
    Comp (iterJump o n) (fun i => upper (μ.real {x | p (x, i)})) :=
  EffENNReal.upper_toReal (hp.upper_measure hμ (by rw [measure_univ]; effective))
    (fun _ => measure_ne_top _ _)

theorem EffP.prob (hp : EffP o n p) (hμ : Comp o μ) :
    Comp (iterJump o (n + 1)) (fun i => μ.real {x | p (x, i)}) :=
  (hp.upper_prob hμ).of_upper_jump

theorem EffP.upper_prob' (hq : EffP o n q) (hμ : Comp o μ) :
    Comp (iterJump o n) (upper (μ.real {x | q x})) :=
  ((hq.comp Comp.prod_fst).upper_prob hμ).app (Comp.nat_val 0)

theorem EffP.prob' (hq : EffP o n q) (hμ : Comp o μ) :
    Comp (iterJump o (n + 1)) (μ.real {x | q x}) :=
  (hq.upper_prob' hμ).of_upper_jump'

end Probability

/-! ## Laws of random variables -/

section

variable {β : Type} [Rep β] [TopologicalSpace β] [TopRep β] [MeasurableSpace β] [BorelSpace β]
  {f : α → β} {b : β → ι → Prop}

theorem EffS.measurable (hf : EffS o n (fun z : α × ι => b (f z.1) z.2))
    (hb : Presents b) : Measurable f := by
  have hbasis (l : List ι) : EffS o n (fun x => ∀ i ∈ l, b (f x) i) :=
    EffS.list_forall hf (Disc.comp l).const
  have : Countable ι := Disc.encode_injective.countable
  refine measurable_of_isOpen fun s hs => ?_
  obtain ⟨o', hs⟩ := (TopRep.open_iff _).mp hs
  have hs' : Comp o' (fun x => x ∈ s) := hs
  obtain ⟨q, _, h⟩ := hs'.decomp hb
  change MeasurableSet {x | f x ∈ s}
  simp only [h, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun l => ?_
  by_cases hl : q l
  · simp only [hl, true_and]
    exact (hbasis l).measurableSet
  · simp only [hl, false_and, Set.ofPred_false]
    exact MeasurableSet.empty

/-- Computability of a law from a uniform complexity bound on observations.
Use also `EffS.measurable` for measurability of the random variable. -/
theorem EffS.map_measure [IsProbabilityMeasure μ] (hf : EffS o n (fun z : α × ι => b (f z.1) z.2))
    (hb : Presents b) (hμ : Comp o μ) :
    Comp (iterJump o n) (μ.map f) := by
  have hb' := hb.comp
  apply (comp_measure_iff_basis hb).mpr
  have ht : EffS o n
      (fun z : α × List (List ι) => ∃ l ∈ z.2, ∀ i ∈ l, b (f z.1) i) := by
    refine EffS.list_exists (EffS.list_forall ?_ Comp.prod_snd) Comp.prod_snd
    exact hf.comp (f := fun z : ((α × List (List ι)) × List ι) × ι =>
      (z.1.1.1, z.2)) (by effective)
  refine (ht.lower_measure hμ (by rw [measure_univ]; effective)).congr fun L => ?_
  have hL : Comp 0 (fun y => ∃ l ∈ L, ∀ i ∈ l, b y i) := by effective
  exact congrArg lower (Measure.map_apply (hf.measurable hb)
    hL.isOpen_pred.measurableSet).symm

end

/-! ### Specialization to the extended line -/

private theorem split_obs {A B : Type} [Rep A] [Rep B] {p q : A × B → Prop}
    (hp : EffS o n p) (hq : EffS o n q) :
    EffS o n (fun z : A × Bool × B => cond z.2.1 (p (z.1, z.2.2)) (q (z.1, z.2.2))) := by
  have h (b : Bool) : EffS o n (fun z : A × Bool × B => z.2.1 = b) :=
    EffS.of_ans (by effective)
  have hd : Comp o (fun z : A × Bool × B => (z.1, z.2.2)) := by effective
  refine (((h true).and (hp.comp hd)).or ((h false).and (hq.comp hd))).congr ?_
  rintro ⟨x, b, y⟩
  cases b <;> simp

private def erealTest (x : EReal) (i : Bool × ℚ) : Prop :=
  cond i.1 (lower x i.2) (upper x i.2)

private theorem erealTest_presents : Presents erealTest := by
  apply Presents.of_test (by unfold erealTest; effective)
  intro A _ g hg
  apply Comp.of_cuts
  · change Comp 0 (fun x r => erealTest (g x) (true, r))
    effective
  · change Comp 0 (fun x r => erealTest (g x) (false, r))
    effective

section

variable {f : α → EReal}
  (hl : EffS o n (fun z : α × ℚ => lower (f z.1) z.2))
  (hu : EffS o n (fun z : α × ℚ => upper (f z.1) z.2))

include hl hu

theorem EffS.measurable_ereal : Measurable f :=
  EffS.measurable (split_obs hl hu) erealTest_presents

theorem EffS.map_measure_ereal [IsProbabilityMeasure μ] (hμ : Comp o μ) :
    Comp (iterJump o n) (μ.map f) :=
  EffS.map_measure (split_obs hl hu) erealTest_presents hμ

end

private def erealTest₂ (x : EReal × EReal) (i : Bool × Bool × ℚ) : Prop :=
  cond i.1 (erealTest x.1 i.2) (erealTest x.2 i.2)

private theorem erealTest₂_presents : Presents erealTest₂ := by
  have ht := erealTest_presents.comp
  apply Presents.of_test (by unfold erealTest₂; effective)
  intro A _ g hg
  change Comp 0 (fun x => ((g x).1, (g x).2))
  apply Comp.pair' <;> apply erealTest_presents.pull
  · change Comp 0 (fun x i => erealTest₂ (g x) (true, i))
    effective
  · change Comp 0 (fun x i => erealTest₂ (g x) (false, i))
    effective

section

variable {f : α → EReal × EReal}
  (hl₁ : EffS o n (fun z : α × ℚ => lower (f z.1).1 z.2))
  (hu₁ : EffS o n (fun z : α × ℚ => upper (f z.1).1 z.2))
  (hl₂ : EffS o n (fun z : α × ℚ => lower (f z.1).2 z.2))
  (hu₂ : EffS o n (fun z : α × ℚ => upper (f z.1).2 z.2))

include hl₁ hu₁ hl₂ hu₂

theorem EffS.measurable_ereal_prod : Measurable f :=
  (EffS.measurable_ereal hl₁ hu₁).prodMk (EffS.measurable_ereal hl₂ hu₂)

theorem EffS.map_measure_ereal_prod [IsProbabilityMeasure μ] (hμ : Comp o μ) :
    Comp (iterJump o n) (μ.map f) :=
  EffS.map_measure (split_obs (split_obs hl₁ hu₁) (split_obs hl₂ hu₂)) erealTest₂_presents hμ

end

/-! ## Majority -/

/-- If a family of Σ tests gives the same answers on a set of positive measure,
the positive answers are enumerable at the corresponding jump. This is a variant,
for uniform tests, of the paper's majority argument; we can work directly on launch
space (no tape coordinates or generalized lowness needed). Rather than use half of a
suitable cylinder, use a threshold on a region cut out by finitely many positive answers.
As in the paper, no algorithm for finding the region is required. -/
theorem EffS.majority [IsProbabilityMeasure μ] {p : α × ι → Prop} {s : ι → Prop}
    (hp : EffS o n p) (hμ : Comp o μ) (h : 0 < μ {x | ∀ i, p (x, i) ↔ s i}) :
    Comp (iterJump o n) s := by
  let S := {x | ∀ i, p (x, i) ↔ s i}
  have hS : 0 < μ.real S := ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
  -- Infimum probability of passing a finite list of tests with positive answers.
  let L := {l : List ι // ∀ i ∈ l, s i}
  have : Nonempty L := ⟨⟨[], by simp⟩⟩
  let A (l : List ι) := {x | ∀ j ∈ l, p (x, j)}
  let a (l : L) := μ.real (A l.val)
  have ha : BddBelow (Set.range a) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨l, rfl⟩
    exact measureReal_nonneg
  obtain ⟨⟨l, hl⟩, hlow⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf a) hS)
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.mpr hlow)
  -- Enumerate lower bounds for the probability of passing this list *and* test i.
  have ht : EffS o n (fun z : α × ι => z.1 ∈ A (z.2 :: l)) := by
    change EffS o n (fun z : α × ι => ∀ j ∈ z.2 :: l, p (z.1, j))
    exact EffS.list_forall (hp.comp (by effective)) (by effective)
  refine ((ht.lower_prob hμ).apply (Disc.comp q).const).congr_iff fun i => ?_
  rw [real_lower]
  change ↑q < μ.real (A (i :: l)) ↔ _
  refine ⟨fun hgt => ?_, fun hi =>
    hq'.trans_le (ciInf_le ha ⟨_, List.forall_mem_cons.mpr ⟨hi, hl⟩⟩)⟩
  -- A negative answer would lose at least μ(S) relative to passing just the list.
  by_contra hi
  have hd : μ.real S ≤ μ.real (A l \ A (i :: l)) := by
    refine measureReal_mono (fun x hx => ⟨fun j hj => (hx j).mpr (hl j hj), ?_⟩)
    exact fun hall => hi ((hx i).mp (List.forall_mem_cons.mp hall).1)
  have hsub : A (i :: l) ⊆ A l := fun _ hall => (List.forall_mem_cons.mp hall).2
  have hm : MeasurableSet (A (i :: l)) :=
    (ht.comp (Comp.id.pair' (Disc.comp i).const)).measurableSet
  rw [measureReal_sdiff hsub hm, le_sub_comm] at hd
  exact (hq.trans hgt).not_ge hd

end
end OAI.MathematicalPhysics.NewtonianGravity.Four
