module

public import OAI.Analysis.AsymptoticField.Growth

/-!
# Countable saturation and approximable sets

A `NClosed` predicate on sequences is a countable intersection of internal
conditions (the prefix `N` distinguishes this from any ambient topology).
These predicates facilitate diagonal arguments (`saturation`): a sequence
of `NClosed` conditions which can be met to any finite extent can be met
simultaneously.

Their complements are `NOpen`. Both classes are preserved under both
quantifiers **over sequences**. `NClosed` conditions are also preserved by
universal quantification over a countable *standard* type (and `NOpen`
dually).
-/

namespace OAI.Analysis

@[expose] public section

namespace AsymptoticField

open Filter

variable {α : ℕ → Type*} {β : ℕ → Type*}

/-- Internal predicate. -/
def NInternal (P : (∀ i, α i) → Prop) : Prop :=
  ∃ p : (i : ℕ) → α i → Prop, ∀ x, P x ↔ Ev i, p i (x i)

/-- Countable intersection of internal conditions. -/
def NClosed (P : (∀ i, α i) → Prop) : Prop :=
  ∃ p : ℕ → (i : ℕ) → α i → Prop, ∀ x, P x ↔ ∀ k, Ev i, p k i (x i)

/-- Complement of an `NClosed` set. -/
def NOpen (P : (∀ i, α i) → Prop) : Prop :=
  NClosed fun x => ¬ P x

section

variable {P Q : (∀ i, α i) → Prop}

theorem NInternal.ev (p : (i : ℕ) → α i → Prop) :
    NInternal (fun x => Ev i, p i (x i)) :=
  ⟨p, fun _ => Iff.rfl⟩

theorem NInternal.congr (h : NInternal P) (e : ∀ x, P x ↔ Q x) : NInternal Q := by
  have : P = Q := funext fun x => propext (e x)
  rwa [← this]

theorem NInternal.comp (h : NInternal P) (f : (i : ℕ) → β i → α i) :
    NInternal (fun x => P (fun i => f i (x i))) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨fun i x => p i (f i x), fun _ => hp _⟩

theorem NClosed.congr (h : NClosed P) (e : ∀ x, P x ↔ Q x) : NClosed Q := by
  have : P = Q := funext fun x => propext (e x)
  rwa [← this]

theorem NClosed.comp (h : NClosed P) (f : (i : ℕ) → β i → α i) :
    NClosed (fun x => P (fun i => f i (x i))) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨fun k i x => p k i (f i x), fun _ => hp _⟩

theorem NOpen.congr (h : NOpen P) (e : ∀ x, P x ↔ Q x) : NOpen Q :=
  NClosed.congr h fun x => not_congr (e x)

theorem NOpen.comp (h : NOpen P) (f : (i : ℕ) → β i → α i) :
    NOpen (fun x => P (fun i => f i (x i))) :=
  NClosed.comp h f

theorem NInternal.const (q : Prop) : NInternal (fun _ : ∀ i, α i => q) :=
  ⟨fun _ _ => q, fun _ => holds_const.symm⟩

theorem NInternal.not (h : NInternal P) : NInternal (fun x => ¬P x) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨fun i x => ¬p i x, fun x => by simp only [hp, holds_not]⟩

theorem NInternal.closed (h : NInternal P) : NClosed P := by
  obtain ⟨p, hp⟩ := h
  exact ⟨fun _ => p, fun x => (hp x).trans ⟨fun h _ => h, fun h => h 0⟩⟩

theorem NInternal.isOpen (h : NInternal P) : NOpen P := h.not.closed

theorem NClosed.ev (p : (i : ℕ) → α i → Prop) :
    NClosed (fun x => Ev i, p i (x i)) := (NInternal.ev p).closed

theorem NOpen.ev (p : (i : ℕ) → α i → Prop) :
    NOpen (fun x => Ev i, p i (x i)) := (NInternal.ev p).isOpen

theorem NClosed.const (q : Prop) : NClosed (fun _ : ∀ i, α i => q) :=
  (NInternal.const q).closed

theorem NOpen.const (q : Prop) : NOpen (fun _ : ∀ i, α i => q) :=
  (NInternal.const q).isOpen

theorem NClosed.not (h : NClosed P) : NOpen (fun x => ¬P x) :=
  h.congr (fun _ => not_not.symm)

theorem NOpen.not (h : NOpen P) : NClosed (fun x => ¬P x) := h

/-- Closed approximations indexed by any countable type. -/
theorem NClosed.of_countable {ι : Type*} [Countable ι]
    (p : ι → (i : ℕ) → α i → Prop)
    (h : ∀ x, P x ↔ ∀ k, Ev i, p k i (x i)) :
    NClosed P := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    apply (NClosed.const True).congr
    intro x
    rw [h]
    simp
  | inr _ =>
    obtain ⟨f, hf⟩ := exists_surjective_nat ι
    exact ⟨fun k => p (f k), fun x => (h x).trans hf.forall⟩

theorem NClosed.forall_countable {ι : Type*} [Countable ι]
    {P : (∀ i, α i) → ι → Prop} (h : ∀ k, NClosed (fun x => P x k)) :
    NClosed (fun x => ∀ k, P x k) := by
  choose p hp using h
  apply NClosed.of_countable (fun k : ι × ℕ => p k.1 k.2)
  intro x
  simp only [hp, Prod.forall]

theorem NOpen.exists_countable {ι : Type*} [Countable ι]
    {P : (∀ i, α i) → ι → Prop} (h : ∀ k, NOpen (fun x => P x k)) :
    NOpen (fun x => ∃ k, P x k) := by
  unfold NOpen
  simp only [not_exists]
  exact NClosed.forall_countable h

theorem NClosed.and (h : NClosed P) (g : NClosed Q) :
    NClosed (fun x => P x ∧ Q x) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ⟨fun k i x => p k i x ∧ q k i x,
    fun x => by simp only [hp, hq, holds_and, forall_and]⟩

theorem NClosed.or (h : NClosed P) (g : NClosed Q) :
    NClosed (fun x => P x ∨ Q x) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  apply NClosed.of_countable (fun k : ℕ × ℕ => fun i x => p k.1 i x ∨ q k.2 i x)
  intro x
  simp only [hp, hq, holds_or, Prod.forall, forall_or_left, forall_or_right]

theorem NOpen.and (h : NOpen P) (g : NOpen Q) :
    NOpen (fun x => P x ∧ Q x) :=
  (h.not.or g.not).congr fun _ => not_and_or.symm

theorem NOpen.or (h : NOpen P) (g : NOpen Q) :
    NOpen (fun x => P x ∨ Q x) :=
  (h.not.and g.not).congr fun _ => not_or.symm

theorem NOpen.imp (h : NOpen P) (g : NClosed Q) :
    NClosed (fun x => P x → Q x) :=
  (h.not.or g).congr fun _ => imp_iff_not_or.symm

theorem NClosed.imp (h : NClosed P) (g : NOpen Q) :
    NOpen (fun x => P x → Q x) :=
  (h.not.or g).congr fun _ => imp_iff_not_or.symm

/-- A representation with decreasing approximations. -/
theorem NClosed.decreasing (h : NClosed P) :
    ∃ p : ℕ → (i : ℕ) → α i → Prop, Antitone p ∧
      ∀ x, P x ↔ ∀ k, Ev i, p k i (x i) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨fun k i x => ∀ j ∈ Set.Iic k, p j i x, ?_, ?_⟩
  · intro k l hkl i x h j hj
    exact h j (le_trans hj hkl)
  · intro x
    rw [hp]
    refine ⟨fun h k => (eventually_all_finite (Set.finite_Iic k)).mpr (fun j _ => h j),
      fun h j => ?_⟩
    exact (h j).mono fun _ h => h j Set.self_mem_Iic

/-! ## The diagonal argument -/

-- Given priority conditions decreasing with k, through any finite
-- level there is an optimizer satisfying every feasible condition.
private theorem optimize {α : Type*} [Nonempty α] (p : ℕ → α → Prop)
    (hp : Antitone p) (n : ℕ) :
    ∃ x, ∀ k ≤ n, (∃ y, p k y) → p k x := by
  classical
  let good := fun k => ∃ y, p k y
  refine ⟨Classical.epsilon (p (Nat.findGreatest good n)), ?_⟩
  intro k hk h
  apply hp (Nat.le_findGreatest (P := good) hk h)
  exact Classical.epsilon_spec (Nat.findGreatest_spec (P := good) hk h)

/-- The diagonal argument for decreasing internal approximations. -/
theorem saturation_decreasing [∀ i, Nonempty (α i)]
    (p : ℕ → (i : ℕ) → α i → Prop) (hp : Antitone p)
    (h : ∀ k, Ev i, ∃ x, p k i x) :
    ∃ x : ∀ i, α i, ∀ k, Ev i, p k i (x i) := by
  choose x hx using fun i => optimize (fun k => p k i) (fun _ _ e => hp e i) i
  refine ⟨x, fun k => ?_⟩
  have hki : Ev i, k ≤ i := Nat.hyperfilter_le_atTop (eventually_ge_atTop k)
  have h' := h k
  internal i
  exact hx i k hki h'

/-- Countable saturation, in a form also supporting `NClosed` predicates. -/
theorem saturation {P : ℕ → (∀ i, α i) → Prop}
    (hc : ∀ k, NClosed (P k))
    (h : ∀ n, ∃ x, ∀ k ≤ n, P k x) :
    ∃ x, ∀ k, P k x := by
  obtain ⟨x₀, _⟩ := h 0
  let : ∀ i, Nonempty (α i) := fun i => ⟨x₀ i⟩
  choose p hp hP using fun k => (hc k).decreasing
  -- The finite condition at stage n simultaneously asks for approximation
  -- n to each of the first n+1 predicates.
  let q := fun n i x => ∀ k ∈ Set.Iic n, p k n i x
  have hq : Antitone q := by
    intro n m e i x h k hk
    exact hp k e i x (h k (le_trans hk e))
  have hf (n) : Ev i, ∃ x, q n i x := by
    obtain ⟨x, hx⟩ := h n
    have hh : Ev i, q n i (x i) :=
      (eventually_all_finite (Set.finite_Iic n)).mpr fun k hk =>
        (hP k x).mp (hx k hk) n
    exact hh.mono fun _ h => ⟨_, h⟩
  obtain ⟨x, hx⟩ := saturation_decreasing q hq hf
  exact ⟨x, fun k => (hP k x).mpr fun n => (hx (max k n)).mono fun _ h =>
    hp k (le_max_right ..) _ _ (h k (le_max_left k n))⟩

theorem saturation_antitone {P : ℕ → (∀ i, α i) → Prop}
    (hc : ∀ k, NClosed (P k)) (hm : Antitone P) (h : ∀ k, ∃ x, P k x) :
    ∃ x, ∀ k, P k x :=
  saturation hc fun n => (h n).imp fun _ hn _ e => hm e _ hn

theorem saturation_internal {p : ℕ → (i : ℕ) → α i → Prop}
    (h : ∀ n, ∃ x : ∀ i, α i, ∀ k ≤ n, Ev i, p k i (x i)) :
    ∃ x : ∀ i, α i, ∀ k, Ev i, p k i (x i) :=
  saturation (fun k => NClosed.ev (p k)) h

theorem saturation_countable {ι : Type*} [Countable ι] {P : ι → (∀ i, α i) → Prop}
    (hc : ∀ k, NClosed (P k))
    (h : ∀ s : Finset ι, ∃ x, ∀ k ∈ s, P k x) :
    ∃ x, ∀ k, P k x := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    exact (h ∅).imp fun _ _ k => isEmptyElim k
  | inr _ =>
    obtain ⟨f, hf⟩ := exists_surjective_nat ι
    have hm (n : ℕ) : ∃ x, ∀ k ≤ n, P (f k) x :=
      (h ((Finset.Iic n).image f)).imp fun _ h k hk =>
        h _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr hk))
    obtain ⟨x, hx⟩ := saturation (fun k => hc (f k)) hm
    exact ⟨x, hf.forall.mpr hx⟩

/-! ## Quantifying over sequences -/

section

variable {R : (∀ i, α i) → (∀ i, β i) → Prop}

theorem NClosed.forall_seq (h : NClosed (fun x : (i : ℕ) → α i × β i =>
    R (fun i => (x i).1) (fun i => (x i).2))) :
    NClosed (fun x => ∀ y, R x y) := by
  cases isEmpty_or_nonempty (∀ i, β i) with
  | inl _ =>
    simp only [IsEmpty.forall_iff]
    exact NClosed.const True
  | inr hne =>
    let : ∀ i, Nonempty (β i) := fun i => hne.map fun f => f i
    obtain ⟨p, hp⟩ := h
    refine ⟨fun k i x => ∀ y, p k i (x, y), fun x => ?_⟩
    simp_rw [holds_all_dep]
    rw [@forall_comm ℕ]
    exact forall_congr' fun y => hp (fun i => (x i, y i))

/-- Uniform internal selection for a closed relation on sequences. -/
theorem NClosed.selection [∀ i, Nonempty (β i)]
    (h : NClosed (fun x : (i : ℕ) → α i × β i =>
      R (fun i => (x i).1) (fun i => (x i).2))) :
    ∃ f : (i : ℕ) → α i → β i, ∀ x y, R x y → R x (fun i => f i (x i)) := by
  obtain ⟨p, hp, hR⟩ := h.decreasing
  choose f hf using fun i x => optimize (fun k y => p k i (x, y)) (fun _ _ e y => hp e i _) i
  refine ⟨f, fun x y hxy => ?_⟩
  apply (hR (fun i => (x i, f i (x i)))).mpr
  intro k
  have hki : Ev i, k ≤ i := Nat.hyperfilter_le_atTop (eventually_ge_atTop k)
  have h' := (hR (fun i => (x i, y i))).mp hxy k
  internal i
  exact hf i _ k hki ⟨_, h'⟩

theorem NClosed.exists_seq (h : NClosed (fun x : (i : ℕ) → α i × β i =>
    R (fun i => (x i).1) (fun i => (x i).2))) :
    NClosed (fun x => ∃ y, R x y) := by
  cases isEmpty_or_nonempty (∀ i, β i) with
  | inl _ =>
    simp
    exact NClosed.const False
  | inr hne =>
    let : ∀ i, Nonempty (β i) := fun i => hne.map fun f => f i
    obtain ⟨f, hf⟩ := h.selection
    exact (h.comp (fun i x => (x, f i x))).congr fun x =>
      ⟨fun r => ⟨_, r⟩, fun e => e.elim (hf x)⟩

theorem NOpen.exists_seq (h : NOpen (fun x : (i : ℕ) → α i × β i =>
    R (fun i => (x i).1) (fun i => (x i).2))) :
    NOpen (fun x => ∃ y, R x y) := by
  unfold NOpen
  simp only [not_exists]
  exact NClosed.forall_seq h.not

theorem NOpen.forall_seq (h : NOpen (fun x : (i : ℕ) → α i × β i =>
    R (fun i => (x i).1) (fun i => (x i).2))) :
    NOpen (fun x => ∀ y, R x y) := by
  unfold NOpen
  simp only [not_forall]
  exact NClosed.exists_seq h.not

end

/-! ## Separation and overspill -/

/-- A closed predicate contained in an open predicate admits an internal
intermediate. -/
theorem NClosed.interpolation (h : NClosed P) (g : NOpen Q) (hpq : ∀ x, P x → Q x) :
    ∃ R, NInternal R ∧ (∀ x, P x → R x) ∧ (∀ x, R x → Q x) := by
  obtain ⟨p, hp, hP⟩ := h.decreasing
  suffices ∃ k, ∀ x : ∀ i, α i, (Ev i, p k i (x i)) → Q x by
    obtain ⟨k, hk⟩ := this
    exact ⟨_, NInternal.ev (p k), fun x h => (hP x).mp h k, hk⟩
  by_contra! hf
  obtain ⟨x, hx⟩ := saturation_antitone
    (fun k => (NClosed.ev (p k)).and g.not)
    (fun _ _ e x h => ⟨h.1.mono (fun i => hp e i (x i)), h.2⟩)
    hf
  exact (hx 0).2 (hpq x ((hP x).mpr fun k => (hx k).1))

/-- Internal predicates are exactly the clopen ones (here meaning
both `NClosed` and `NOpen`). -/
theorem ninternal_iff : NInternal P ↔ NClosed P ∧ NOpen P := by
  constructor
  · exact fun h => ⟨h.closed, h.isOpen⟩
  · rintro ⟨h, g⟩
    obtain ⟨R, hR, hpr, hrp⟩ := h.interpolation g (fun _ => id)
    exact hR.congr fun x => ⟨hrp x, hpr x⟩

/-- Overspill for closed predicates on
nonstandard natural numbers. -/
theorem overspill {P : RepresentativeSequence ℕ → Prop} (hc : NClosed P)
    (h : ∀ k, P (fun _ => k)) :
    ∃ K : RepresentativeSequence ℕ, (∀ m, Ev i, m ≤ K i) ∧ P K := by
  obtain ⟨K, hK⟩ := saturation (fun m => (NClosed.ev (fun _ k => m ≤ k)).and hc)
    (fun n => ⟨fun _ => n, fun _ e => ⟨holds_of_all (fun _ => e), h n⟩⟩)
  exact ⟨K, fun m => (hK m).1, (hK 0).2⟩

theorem NClosed.finite_subcover {ι : Type*} [Countable ι]
    {Q : ι → (∀ i, α i) → Prop}
    (hc : NClosed P) (ho : ∀ k, NOpen (Q k))
    (h : ∀ x, P x → ∃ k, Q k x) :
    ∃ s : Finset ι, ∀ x, P x → ∃ k ∈ s, Q k x := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨∅, fun x hx => (h x hx).elim fun k => isEmptyElim k⟩
  | inr hne =>
    by_contra! hf
    obtain ⟨x, hx⟩ := saturation_countable
      (fun k => hc.and (ho k).not)
      (fun s => (hf s).imp fun _ h k hk => ⟨h.1, h.2 k hk⟩)
    obtain ⟨k⟩ := hne
    obtain ⟨j, hj⟩ := h x (hx k).1
    exact (hx j).2 hj

end

/-!
## Saturation for growth conditions; the `ns_closed` tactic

`Growth` and `Rapid` are closed conditions; `Smaller`, `BoundedBy`, `PolyGrowth`
are open conditions.

These results are stated for arguments depending on a sequence variable only
in a pointwise manner (`LocalSeq`).
-/

/-- A map of sequences which is pointwise (literally, not just on an
ultrafilter-large set). -/
def LocalSeq (f : (∀ i, α i) → ∀ i, β i) : Prop :=
  ∃ g : (i : ℕ) → α i → β i, f = fun x i => g i (x i)

theorem LocalSeq.of (g : (i : ℕ) → α i → β i) :
    LocalSeq (fun x i => g i (x i)) := ⟨g, rfl⟩

theorem LocalSeq.closed_holds {p : (∀ i, α i) → RepresentativeSequence Prop} (hp : LocalSeq p) :
    NClosed (fun x => Holds (p x)) := by
  obtain ⟨g, rfl⟩ := hp
  exact NClosed.ev g

theorem LocalSeq.open_holds {p : (∀ i, α i) → RepresentativeSequence Prop} (hp : LocalSeq p) :
    NOpen (fun x => Holds (p x)) := by
  obtain ⟨g, rfl⟩ := hp
  exact NOpen.ev g

variable {E : ℕ → Type*} [∀ i, SeminormedAddCommGroup (E i)]
  {f : (∀ i, α i) → (∀ i, E i)}
  {r : (∀ i, α i) → RepresentativeSequence ℝ}

theorem LocalSeq.open_boundedBy (hf : LocalSeq f) (hr : LocalSeq r) :
    NOpen (fun x => f x ≲ r x) := by
  obtain ⟨g, rfl⟩ := hf
  obtain ⟨s, rfl⟩ := hr
  refine (NOpen.exists_countable (fun k : ℕ => NOpen.ev
    (fun i x => ‖g i x‖ ≤ (k + 1 : ℝ) * |s i x|))).congr fun x => ?_
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by positivity, hk⟩
  · rintro ⟨C, _, h⟩
    obtain ⟨k, hk⟩ := exists_nat_gt C
    refine ⟨k, ?_⟩
    internal i
    exact h.trans (mul_le_mul_of_nonneg_right ((hk.trans (lt_add_one _)).le) (abs_nonneg _))

variable [Scale]

theorem LocalSeq.closed_growth (hf : LocalSeq f) (hr : LocalSeq r) :
    NClosed (fun x => f x ≼ r x) := by
  obtain ⟨g, rfl⟩ := hf
  obtain ⟨s, rfl⟩ := hr
  refine (NClosed.forall_countable (fun q : {q : ℚ // 0 < (q : ℝ)} => NClosed.ev
    (fun i x => ‖g i x‖ ≤ scalePower q.val i * |s i x|))).congr fun x => ?_
  refine ⟨?_, fun h q => h q.val q.property⟩
  intro h ε hε
  obtain ⟨q, hq, hqε⟩ := exists_rat_btwn hε
  have h' := h ⟨q, hq⟩
  internal i
  exact h'.trans (mul_le_mul_of_nonneg_right (scalePower_mono hqε.le i) (abs_nonneg _))

theorem LocalSeq.open_smaller (hf : LocalSeq f) (hr : LocalSeq r) :
    NOpen (fun x => f x ≺ r x) := by
  have hm : LocalSeq (fun x => mag (f x)) := by
    obtain ⟨g, rfl⟩ := hf
    exact LocalSeq.of (fun i x => ‖g i x‖)
  exact (hr.closed_growth hm).not.congr fun _ =>
    smaller_iff_not_growth.symm.trans smaller_mag

theorem LocalSeq.open_polyGrowth (hf : LocalSeq f) : NOpen (fun x => PolyGrowth (f x)) := by
  obtain ⟨g, rfl⟩ := hf
  refine (NOpen.exists_countable (fun k : ℕ => NOpen.ev
    (fun i x => ‖g i x‖ ≤ scalePower k i))).congr fun x => ?_
  rw [polyGrowth_iff_le_scalePower]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨a, ha⟩
    obtain ⟨k, hk⟩ := exists_nat_gt a
    refine ⟨k, ?_⟩
    internal i
    exact ha.trans (scalePower_mono hk.le i)

theorem LocalSeq.closed_rapid (hf : LocalSeq f) : NClosed (fun x => Rapid (f x)) := by
  obtain ⟨g, rfl⟩ := hf
  refine (NClosed.forall_countable (fun k : ℕ => NClosed.ev
    (fun i x => ‖g i x‖ ≤ scalePower (-(k : ℝ)) i))).congr fun x => ?_
  rw [rapid_iff_le_scalePower]
  refine ⟨?_, fun h _ => h _⟩
  intro h a
  obtain ⟨k, hk⟩ := exists_nat_gt (-a)
  have h' := h k
  internal i
  exact h'.trans (scalePower_mono (neg_le.mp hk.le) i)

end AsymptoticField
end

public meta section

namespace AsymptoticField.NClosedTac

open Lean Meta Elab Tactic

/-- A fallback for sequences formed using pointwise algebra operations. -/
def simplifyPi (e : Expr) : MetaM Expr := do
  let lemmas := #[``Pi.add_apply, ``Pi.mul_apply, ``Pi.neg_apply, ``Pi.sub_apply,
    ``Pi.inv_apply, ``Pi.div_apply, ``Pi.pow_apply, ``Pi.smul_apply, ``mag_apply]
  let thms ← lemmas.foldlM (fun (s : SimpTheorems) n => s.addConst n) {}
  let ctx ← Simp.mkContext (simpTheorems := #[thms])
  return (← dsimp e ctx).1

/-- Solve a `LocalSeq f` goal by abstraction, if sequence dependency is
explicitly pointwise. -/
def localSeq (g : MVarId) (ty : Expr) : MetaM Unit := do
  let #[α, _, f] := ty.getAppArgs | throwError "expected LocalSeq"
  let sTy := mkForall `i .default (mkConst ``Nat) (mkApp α (.bvar 0))
  let body ← withLocalDeclD `x sTy fun x =>
    withLocalDeclD `i (mkConst ``Nat) fun i =>
    withLocalDeclD `a (mkApp α i) fun a => do
      let abstractApp (body : Expr) : Expr :=
        body.replace fun e => if e == mkApp x i then some a else none
      let body ← Core.betaReduce (mkApp2 f x i)
      let mut v := abstractApp body
      if v.containsFVar x.fvarId! then
        v := abstractApp (← simplifyPi body)
        if v.containsFVar x.fvarId! then
          throwError "not explicitly pointwise"
      mkLambdaFVars #[i, a] v

  -- Abstraction was syntactic; ensure well typed, then unify the resulting
  -- pointwise witness with the goal.
  check body
  let pf := mkAppN (mkConst ``LocalSeq.of ty.getAppFn.constLevels!) (ty.getAppArgs.pop.push body)
  g.assignIfDefEq pf

/-- Candidate rules according to head symbol of the predicate. -/
def rules (closed : Bool) (ty : Expr) : MetaM (List Name) := do
  let #[α, p] := ty.getAppArgs | return []
  let sTy := mkForall `i .default (mkConst ``Nat) (mkApp α (.bvar 0))
  withLocalDeclD `x sTy fun x => do
    let body := (mkApp p x).headBeta
    if !(body.containsFVar x.fvarId!) then
      return [if closed then ``NClosed.const else ``NOpen.const]
    if let .forallE _ dom _ _ := body.consumeMData then
      if ← isProp dom then
        return [if closed then ``NOpen.imp else ``NClosed.imp]
      return if closed then [``NClosed.forall_seq, ``NClosed.forall_countable]
        else [``NOpen.forall_seq]
    return match body.getAppFn.constName? with
    | some ``And => [if closed then ``NClosed.and else ``NOpen.and]
    | some ``Or => [if closed then ``NClosed.or else ``NOpen.or]
    | some ``Not => [if closed then ``NOpen.not else ``NClosed.not]
    | some ``Exists =>
      if closed then [``NClosed.exists_seq] else [``NOpen.exists_seq, ``NOpen.exists_countable]
    | some ``Holds => [if closed then ``LocalSeq.closed_holds else ``LocalSeq.open_holds]

    | some ``Growth => if closed then [``LocalSeq.closed_growth] else []
    | some ``Rapid => if closed then [``LocalSeq.closed_rapid] else []
    | some ``PolyGrowth => if closed then [] else [``LocalSeq.open_polyGrowth]
    | some ``BoundedBy => if closed then [] else [``LocalSeq.open_boundedBy]
    | some ``Smaller => if closed then [] else [``LocalSeq.open_smaller]
    | _ => []

/-- One tactic step. -/
def step (extra : List Name) (g : MVarId) : MetaM (Option (List MVarId)) :=
  g.withContext do
    if ← g.isAssigned then return some []
    let ty := (← instantiateMVars (← g.getType)).consumeMData
    if ty.isForall then
      return some [(← g.intro1P).2]
    if ty.isAppOf ``LocalSeq then
      if !ty.hasMVar then
        if (← observing? (localSeq g ty)).isSome then return some []
      return none
    let closed := ty.isAppOf ``NClosed
    unless closed || ty.isAppOf ``NOpen do return none
    for rule in (← rules closed ty) ++ extra do
      if let some gs ← observing? (withReducible (g.applyConst rule)) then return some gs
    if ← withReducible g.assumptionCore then return some []
    return none

/-- Recursive tactic, with a depth bound. -/
def solve (extra : List Name) : Nat → MVarId → MetaM (List MVarId)
  | 0, g => pure [g]
  | k+1, g => do
    checkSystem "ns_closed"
    match ← step extra g with
    | some gs => gs.flatMapM (solve extra k)
    | none => pure [g]

/--
Try to prove an `NClosed`, `NOpen`, or `LocalSeq` goal. Recognizes logic (including
both quantifiers over sequences), `Ev`, and growth comparisons. Leaves unrecognized
subgoals. Write pointwise dependencies explicitly: `fun i => foo (x i)`.
Does not unfold definitions. `ns_closed [lemma1, lemma2]` provides extra
closure lemmas to try applying.
-/
syntax &"ns_closed" (" [" ident,* "]")? : tactic
elab_rules : tactic
  | `(tactic| ns_closed $[[$ids,*]]?) => do
      let extra ← match ids with
        | some ids => ids.getElems.toList.mapM fun id =>
          realizeGlobalConstNoOverloadWithInfo id
        | none => pure []
      liftMetaTactic (solve extra 128)

end AsymptoticField.NClosedTac

end

end OAI.Analysis
