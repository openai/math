module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSat

/-!
# Countable saturation and internal selection

If a countable family of Sat predicates is finitely satisfiable then it
is simultaneously satisfiable (`Sat.compact`). Sat predicates are closed
under conjunction (even countable), finite disjunction and both universal
and existential quantification over sequences.

Moreover, existential quantifiers for a Sat relation can be *uniformly*
instantiated by an internal function: see `Sat.selector`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat

set_option autoImplicit false

variable {X Y : ℋ (Type*)} {P Q : (ℋ X) → Prop} {x y : ℋ X}

/-! ### Basic closure -/

theorem iff (h : Sat P) (he : ∀ x : ℋ X, P x ↔ Q x) : Sat Q :=
  h.imp fun _ hp x => (he x).symm.trans (hp x)

theorem congr (h : Sat P) (hx : P x) (he : Ev (x = y)) : P y := by
  obtain ⟨F, h⟩ := h
  rw [h] at hx ⊢
  intro n
  evt [he, hx n] with he hx
  exact he ▸ hx

theorem congr_iff (h : Sat P) (he : Ev (x = y)) : P x ↔ P y :=
  ⟨(h.congr · he), fun hy => h.congr hy (he.mono fun he => he.symm)⟩

theorem comp (h : Sat P) (f : ℋ (Y → X)) : Sat fun y : ℋ Y => P (f y) :=
  let ⟨F, h⟩ := h
  ⟨fun n => fun y => F n (f y), fun y => h (f y)⟩

theorem ev (p : ℋ (X → Prop)) : Sat fun x : ℋ X => Ev (p x) :=
  ⟨fun _ => p, fun _ => (forall_const (α := ℕ)).symm⟩

theorem const (p : Prop) : Sat fun _ : ℋ X => p :=
  (ev (fun _ => p)).iff fun _ => Ev.const_iff

theorem and (hp : Sat P) (hq : Sat Q) : Sat fun x : ℋ X => P x ∧ Q x := by
  obtain ⟨F, hp⟩ := hp
  obtain ⟨G, hq⟩ := hq
  refine ⟨fun n => fun x => F n x ∧ G n x, fun x => ?_⟩
  simp only [hp, hq, Ev.and_iff, forall_and]

theorem of_countable {ι : Type*} [Countable ι] (p : ι → ℋ (X → Prop)) :
    Sat fun x : ℋ X => ∀ i, Ev (p i x) := by
  cases isEmpty_or_nonempty ι
  · exact (const True).iff fun _ => (iff_true_intro (isEmptyElim ·)).symm
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    exact ⟨fun n => p (e n), fun _ => he.forall⟩

theorem all {ι : Type*} [Countable ι] {R : ι → (ℋ X) → Prop} (h : ∀ i, Sat (R i)) :
    Sat fun x : ℋ X => ∀ i, R i x := by
  choose F h using h
  apply (of_countable fun i : ι × ℕ => F i.1 i.2).iff
  intro x
  simp only [h, Prod.forall]

theorem or (hp : Sat P) (hq : Sat Q) : Sat fun x : ℋ X => P x ∨ Q x := by
  obtain ⟨F, hp⟩ := hp
  obtain ⟨G, hq⟩ := hq
  apply (of_countable fun n : ℕ × ℕ => fun x => F n.1 x ∨ G n.2 x).iff
  intro x
  simp only [hp, hq, Prod.forall, Ev.or_iff, forall_or_left, forall_or_right]

theorem imp (hp : Sat fun x : ℋ X => ¬ P x) (hq : Sat Q) :
    Sat fun x : ℋ X => P x → Q x :=
  (hp.or hq).iff fun _ => imp_iff_not_or.symm

theorem ex_finite {ι : Type*} [Finite ι] {R : ι → (ℋ X) → Prop} (h : ∀ i, Sat (R i)) :
    Sat fun x : ℋ X => ∃ i, R i x := by
  classical
  have (s : Finset ι) : Sat fun x : ℋ X => ∃ i ∈ s, R i x := by
    induction s using Finset.induction_on with
    | empty => simpa using const (X := X) False
    | insert i s _ ih =>
      simpa only [Finset.exists_mem_insert] using (h i).or ih
  let ft := Fintype.ofFinite ι
  simpa only [Finset.mem_univ, true_and] using this Finset.univ

variable {R : (ℋ X) → (ℋ Y) → Prop}

theorem all_seq (h : Sat fun z : ℋ (X × Y) => R z.1 z.2) :
    Sat fun x : ℋ X => ∀ y : ℋ Y, R x y := by
  rcases isEmpty_or_nonempty (ℋ Y) with hY | ⟨⟨y⟩⟩
  · exact (const True).iff fun _ => (iff_true_intro (fun y : ℋ Y => isEmptyElim (@y))).symm
  · let : ∀ [Cur], Nonempty Y := ⟨y⟩
    obtain ⟨F, h⟩ := h
    have h' (x : ℋ X) (y : ℋ Y) : R x y ↔ ∀ n, Ev (F n (x, y)) := h (x, y)
    refine ⟨fun n => fun x => ∀ y, F n (x, y), fun x => ?_⟩
    simp only [h', Ev.forall_dep]
    exact forall_comm

/-! ### Internal choice -/

private theorem localChoice {Y : Type*} [Nonempty Y] (p : ℕ → Y → Prop) (m : ℕ) :
    ∃ y : Y, ∀ n ≤ m, (∃ y, ∀ i ≤ n, p i y) → p n y := by
  classical
  let ok n y := ∀ i ≤ n, p i y
  let possible n := ∃ y, ok n y
  -- Aim for a largest achievable n up to m.
  let N := Nat.findGreatest possible m
  refine ⟨Classical.epsilon (ok N), fun n hn (h : possible n) => ?_⟩
  have hN : possible N := Nat.findGreatest_spec hn h
  exact Classical.epsilon_spec hN n (Nat.le_findGreatest hn h)

private theorem ev_all_le {p : ℕ → ℋ Prop} {n : ℕ} (h : ∀ i ≤ n, Ev (p i)) :
    Ev (∀ i ≤ n, p i) :=
  (Filter.eventually_all_finite (p := @p) (Set.finite_le_nat n)).mpr h

/-- Internal diagonal choice function: simultaneously gets the `n`th
constraint for each (standard) `n` whose initial segment is solvable.
At index `Cur`, attempt up to constraint number `Cur.n`. -/
theorem diagonal [∀ [Cur], Nonempty Y] (p : ℕ → ℋ (X → Y → Prop)) :
    ∃ f : ℋ (X → Y), ∀ x : ℋ X, ∀ n,
      (∃ y : ℋ Y, ∀ i ≤ n, Ev (p i x y)) → Ev (p n x (f x)) := by
  refine ⟨(fun x => (localChoice (fun i => p i x) Cur.n).choose), ?_⟩
  rintro x n ⟨y, hy⟩
  evt [ev_all_le hy, Ev.le_n n] with hy hn
  exact (localChoice _ _).choose_spec n hn ⟨y, hy⟩

/-- Internal selection. Any Sat relation has an internal partial choice,
defined everywhere and solving the relation whenever it is solvable. -/
theorem selector [∀ [Cur], Nonempty Y]
    (h : Sat fun z : ℋ (X × Y) => R z.1 z.2) :
    ∃ f : ℋ (X → Y), ∀ x : ℋ X, (∃ y : ℋ Y, R x y) → R x (f x) := by
  obtain ⟨F, h⟩ := h
  obtain ⟨f, hf⟩ := diagonal fun i => fun x y => F i (x, y)
  refine ⟨f, ?_⟩
  rintro x ⟨y, hy⟩
  exact (h (x, f x)).mpr fun n => hf x n ⟨y, fun i _ => (h (x, y)).mp hy i⟩

theorem ex_seq (h : Sat fun z : ℋ (X × Y) => R z.1 z.2) :
    Sat fun x : ℋ X => ∃ y : ℋ Y, R x y := by
  rcases isEmpty_or_nonempty (ℋ Y) with hY | ⟨⟨y⟩⟩
  · exact (const False).iff fun _ => (iff_false_intro (fun ⟨y, _⟩ => isEmptyElim (@y))).symm
  · let : ∀ [Cur], Nonempty Y := ⟨y⟩
    obtain ⟨f, hf⟩ := selector (R := R) h
    exact (h.comp fun x => (x, f x)).iff fun x => ⟨fun hx => ⟨_, hx⟩, hf x⟩

/-! ### Compactness -/

theorem compact_ev_nat (p : ℕ → ℋ (X → Prop))
    (h : ∀ n, ∃ x : ℋ X, ∀ i ≤ n, Ev (p i x)) :
    ∃ x : ℋ X, ∀ i, Ev (p i x) := by
  obtain ⟨x, _⟩ := h 0
  let : ∀ [Cur], Nonempty X := ⟨x⟩
  obtain ⟨f, hf⟩ := diagonal fun i => fun (_ : Unit) x => p i x
  exact ⟨_, fun i => hf () i (h i)⟩

theorem compact_ev {ι : Type*} [Countable ι] (p : ι → ℋ (X → Prop))
    (h : ∀ s : Finset ι, ∃ x : ℋ X, ∀ i ∈ s, Ev (p i x)) :
    ∃ x : ℋ X, ∀ i, Ev (p i x) := by
  classical
  cases isEmpty_or_nonempty ι
  · obtain ⟨x, _⟩ := h ∅
    exact ⟨x, isEmptyElim⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have : ∀ n, ∃ x : ℋ X, ∀ i ≤ n, Ev (p (e i) x) := by
    intro n
    obtain ⟨x, hx⟩ := h ((Finset.range (n+1)).image e)
    exact ⟨x, fun i hi => hx _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))⟩
  obtain ⟨x, hx⟩ := compact_ev_nat (fun i => p (e i)) this
  exact ⟨x, he.forall.mpr hx⟩

/-- Countable compactness for Sat predicates. Expand each predicate as a
countable intersection to reduce to the internal case. -/
theorem compact {ι : Type*} [Countable ι] {P : ι → (ℋ X) → Prop}
    (hs : ∀ i, Sat (P i))
    (h : ∀ s : Finset ι, ∃ x : ℋ X, ∀ i ∈ s, P i x) :
    ∃ x : ℋ X, ∀ i, P i x := by
  classical
  choose F hF using hs
  have : ∀ s : Finset (ι × ℕ), ∃ x : ℋ X, ∀ i ∈ s, Ev (F i.1 i.2 x) := by
    intro s
    obtain ⟨x, hx⟩ := h (s.image Prod.fst)
    exact ⟨x, fun i hi => (hF _ _).mp (hx _ (Finset.mem_image_of_mem _ hi)) _⟩
  obtain ⟨x, hx⟩ := compact_ev (fun i : ι × ℕ => F i.1 i.2) this
  exact ⟨x, fun i => (hF _ _).mpr fun n => hx (i, n)⟩

/-- Countable compactness, checking finite satisfiability on initial segments. -/
theorem compact_nat {P : ℕ → (ℋ X) → Prop}
    (hs : ∀ i, Sat (P i))
    (h : ∀ n, ∃ x : ℋ X, ∀ i ≤ n, P i x) :
    ∃ x : ℋ X, ∀ i, P i x := by
  apply compact hs
  intro s
  obtain ⟨x, hx⟩ := h (s.sup id)
  exact ⟨x, fun i hi => hx i (Finset.le_sup (f := id) hi)⟩

/-- Like `compact_nat`, on the locus of a Sat predicate. -/
theorem compact_nat_in (hp : Sat P) {Q : ℕ → (ℋ X) → Prop}
    (hs : ∀ i, Sat (Q i))
    (h : ∀ n, ∃ x : ℋ X, P x ∧ ∀ i ≤ n, Q i x) :
    ∃ x : ℋ X, P x ∧ ∀ i, Q i x := by
  have : ∀ n, ∃ x : ℋ X, ∀ i ≤ n, P x ∧ Q i x := fun n =>
    let ⟨x, hx, hx'⟩ := h n
    ⟨x, fun i hi => ⟨hx, hx' i hi⟩⟩
  obtain ⟨x, hx⟩ := compact_nat (fun i => hp.and (hs i)) this
  exact ⟨x, (hx 0).1, fun i => (hx i).2⟩

/-- Finite-stage conclusion by compactness in the Sat locus `P`. -/
theorem finite_stage (hp : Sat P) {Q : ℕ → (ℋ X) → Prop}
    (hs : ∀ i, Sat (Q i))
    (h : ∀ x : ℋ X, P x → ¬ ∀ i, Q i x) :
    ∃ n, ∀ x : ℋ X, P x → ¬ ∀ i ≤ n, Q i x := by
  by_contra! hn
  obtain ⟨x, hx, hx'⟩ := hp.compact_nat_in hs hn
  exact h x hx hx'

/-- Separate disjoint Sat predicates by an internal predicate. -/
theorem separate (hp : Sat P) (hq : Sat Q) (h : ∀ x : ℋ X, Q x → ¬ P x) :
    ∃ p : ℋ (X → Prop), (∀ x : ℋ X, P x → Ev (p x)) ∧
      (∀ x : ℋ X, Q x → ¬ Ev (p x)) := by
  obtain ⟨F, hp⟩ := hp
  obtain ⟨n, hn⟩ := hq.finite_stage (fun i => ev (F i)) fun x hx hx' =>
    h _ hx ((hp x).mpr hx')
  exact ⟨(fun x => ∀ i ≤ n, F i x),
    fun x hx => ev_all_le fun i _ => (hp x).mp hx i,
    fun x hx hx' => hn x hx fun i hi => hx'.mono fun hx => hx i hi⟩

/-- Find a uniform stage for a co-Sat conclusion. -/
theorem uniform (hp : Sat P) {Q : ℕ → (ℋ X) → Prop}
    (hs : ∀ i, Sat fun x : ℋ X => ¬ Q i x)
    (hm : ∀ x : ℋ X, ∀ i j : ℕ, i ≤ j → Q i x → Q j x)
    (h : ∀ x : ℋ X, P x → ∃ i, Q i x) :
    ∃ i, ∀ x : ℋ X, P x → Q i x := by
  obtain ⟨n, hn⟩ := hp.finite_stage hs fun x hx hnot =>
    (h x hx).elim fun i hi => hnot i hi
  exact ⟨n, fun x hx => of_not_not fun hq =>
    hn x hx fun i hi hi' => hq (hm x i n hi hi')⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat
