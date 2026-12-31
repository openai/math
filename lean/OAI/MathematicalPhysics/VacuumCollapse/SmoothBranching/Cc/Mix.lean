module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
public import Mathlib.Tactic.DeriveFintype

/-!
# Mixed slots and the quartic symbol

Shared algebra of mixed Taylor coefficients for gate expansions; in
particular, definition of the Cc4 frozen quartic gate symbol (`kernel`).

* `parts S n`: ordered partitions of the slot set `S`.
* `mix`: nonlinear part of mixed coefficient given Taylor tables.
* `slotRoll`: generic recursion from leaves via proper subsets.
* `Blend`: helpers for multilinearity in the leaves.
* `taylor` of the negative wave residual in jet coordinates.
* `src`, `amp`, `kernel`: the Fourier slot calculation (logic:
  usual symbol; write: residue at the triple pole). It is defined
  directly in the variables of the wave system.

The generic part has slot type `α`, input/output indices `I`/`J`, and
coefficient semiring `K`. The symbol uses `JetIx I`, `I` as input
and output indices, and complex coefficients; slot type in Cc4 will
be `Fin 4`. No sign pattern is built in here: use actual (signed)
frequencies, and conjugate leaf amplitudes as needed before applying
the kernel.

Use `slotInduction` and `amp_singleton`, `amp_step` to reason
about this recursion. For performance, it may help to make certain
definitions locally irreducible: in particular `slotRoll` and
`parts` are not meant to be unfolded directly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ContDiff FastInstances
open WJ Finset Classical

variable {α I J K R X Y : Type*} {n : ℕ}

/-! ## Ordered partitions -/

/-- An ordered partition with nonempty parts. -/
structure IsPart (S : Finset α) (p : Fin n → Finset α) : Prop where
  total : ∑ l, (p l).val = S.val
  nonempty (l : Fin n) : (p l).Nonempty

namespace IsPart

variable {S : Finset α} {p : Fin n → Finset α}

theorem subset (h : IsPart S p) (l : Fin n) : p l ⊆ S := by
  have : (p l).val ≤ S.val := by
    rw [← h.total]
    exact single_le_sum (f := fun j => (p j).val) (fun _ _ => zero_le) (mem_univ l)
  exact Multiset.subset_of_le this

theorem sum_card (h : IsPart S p) : ∑ l, (p l).card = S.card :=
  (Multiset.card_sum _ _).symm.trans (congrArg Multiset.card h.total)

theorem card_le (h : IsPart S p) : n ≤ S.card :=
  calc
    _ = ∑ _ : Fin n, 1 := by simp
    _ ≤ ∑ l, (p l).card := sum_le_sum fun l _ => (h.nonempty l).card_pos
    _ = _ := h.sum_card

/-- Each part `P` leaves room for `n-1` other labels. -/
theorem card_add_le (h : IsPart S p) (l : Fin n) : (p l).card + (n - 1) ≤ S.card := by
  rw [← h.sum_card, ← add_sum_erase _ _ (mem_univ l)]
  refine Nat.add_le_add_left ?_ _
  calc
    _ = ∑ _ ∈ univ.erase l, 1 := by simp
    _ ≤ _ := sum_le_sum fun j _ => (h.nonempty j).card_pos

theorem ssubset (h : IsPart S p) (hn : 2 ≤ n) (l : Fin n) : p l ⊂ S := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨h.subset l, fun he => ?_⟩
  have := h.card_add_le l
  rw [he] at this
  omega

theorem sum_sum [AddCommMonoid X] (h : IsPart S p) (f : α → X) :
    ∑ l, ∑ i ∈ p l, f i = ∑ i ∈ S, f i := by
  let F := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom f)
  change ∑ l, F (p l).val = F S.val
  rw [← map_sum, h.total]

theorem prod_prod [CommMonoid X] (h : IsPart S p) (f : α → X) :
    ∏ l, ∏ i ∈ p l, f i = ∏ i ∈ S, f i :=
  h.sum_sum (fun i => Additive.ofMul (f i))

theorem existsUnique (h : IsPart S p) {a : α} (ha : a ∈ S) :
    ∃! l, a ∈ p l := by
  have : #{l | a ∈ p l} = 1 :=
    calc
      _ = ∑ l, ∑ i ∈ p l, if a = i then 1 else 0 := by simp
      _ = 1 := by rw [h.sum_sum]; simp [ha]
  simpa only [mem_filter, mem_univ, true_and] using card_eq_one_iff_existsUnique.mp this

end IsPart

def parts [Fintype α] (S : Finset α) (n : ℕ) : Finset (Fin n → Finset α) :=
  univ.filter (IsPart S)

theorem mem_parts [Fintype α] {S : Finset α} {p : Fin n → Finset α} :
    p ∈ parts S n ↔ IsPart S p := mem_filter.trans (and_iff_right (mem_univ _))

/-! ## Mixed coefficients -/

abbrev Table (I J K : Type*) := ∀ n : ℕ, (Fin n → I) → J → K

abbrev Weight (α K : Type*) := ∀ n : ℕ, (Fin n → Finset α) → K

section
variable [Fintype α] [Fintype I] [CommSemiring K]

/-- Nonlinear part of a squarefree mixed coefficient. The supplied
weights are normally all one, except when extracting special terms
(e.g. pole terms). Tables are assumed to include factorials. -/
def mix (T : Table I J K) (u : Finset α → I → K)
    (S : Finset α) (w : Weight α K) (j : J) : K :=
  ∑ n ∈ Icc 2 S.card, ∑ p ∈ parts S n, ∑ i,
    w n p * T n i j * ∏ l, u (p l) (i l)

theorem mix_congr {T T' : Table I J K} {u u' : Finset α → I → K}
    {S : Finset α} {w w' : Weight α K}
    (hT : ∀ n ∈ Icc 2 S.card, T n = T' n)
    (hu : ∀ A, A.Nonempty → A ⊂ S → u A = u' A)
    (hw : ∀ n ∈ Icc 2 S.card, ∀ p ∈ parts S n, w n p = w' n p) :
    mix T u S w = mix T' u' S w' := by
  funext j
  refine sum_congr rfl fun n hn => sum_congr rfl fun p hp => sum_congr rfl fun i _ => ?_
  rw [hw _ hn _ hp, hT _ hn]
  replace hp := mem_parts.mp hp
  exact congrArg _ (prod_congr rfl fun l _ => congrFun
    (hu _ (hp.nonempty _) (hp.ssubset (mem_Icc.mp hn).1 _)) _)

theorem mix_congr_input {T : Table I J K} {u u' : Finset α → I → K}
    {S : Finset α} {w : Weight α K}
    (hu : ∀ A, A.Nonempty → A ⊂ S → u A = u' A) :
    mix T u S w = mix T u' S w :=
  mix_congr (fun _ _ => rfl) hu (fun _ _ _ _ => rfl)

theorem map_mix {L : Type*} [CommSemiring L] (f : K →+* L)
    (T : Table I J K) (u : Finset α → I → K)
    (S : Finset α) (w : Weight α K) (j : J) :
    f (mix T u S w j) =
      mix (fun n i j => f (T n i j)) (fun A i => f (u A i)) S (fun n p => f (w n p)) j := by
  simp only [mix, map_sum, map_mul, map_prod]

/-- In the mixed product, label-wise factors pull out to an
overall factor. For example, use for exponentials. -/
theorem mix_scale (T : Table I J K) (u : Finset α → I → K)
    (c : α → K) (S : Finset α) (w : Weight α K) :
    mix T (fun A => (∏ a ∈ A, c a) • u A) S w =
      (∏ a ∈ S, c a) • mix T u S w := by
  funext j
  simp only [mix, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, Finset.mul_sum]
  refine sum_congr rfl fun n _ => sum_congr rfl fun p hp => sum_congr rfl fun i _ => ?_
  rw [(mem_parts.mp hp).prod_prod, mul_left_comm]

end

/-! ## Slot recursion -/

/-- Induction on the nonempty slot set: singleton and compound cases.
Use `induction S, hne using slotInduction with ...`. -/
theorem slotInduction {motive : (S : Finset α) → S.Nonempty → Prop}
    (S : Finset α) (hne : S.Nonempty)
    (leaf : ∀ a, motive {a} (singleton_nonempty a))
    (step : ∀ S (_ : 2 ≤ S.card), (∀ A (h : A.Nonempty), A ⊂ S → motive A h) →
      motive S (card_pos.mp (by omega))) :
    motive S hne := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases Nat.eq_or_lt_of_le hne.card_pos with h | h
    · obtain ⟨a, rfl⟩ := card_eq_one.mp h.symm
      exact leaf _
    · exact step _ h (fun _ ha hs => ih _ hs ha)

section
variable [Zero X] (leaf : α → X) (op : (Finset α → X) → Finset α → X)

/-- Recursion on the nonempty slot set. Intended when `op` at `S`
depends on its input only through proper nonempty subsets. -/
def slotRoll : Finset α → X :=
  wellFounded_lt.fix fun S f =>
    if 2 ≤ S.card then
      op (fun A => if h : A ⊂ S then f A h else 0) S
    else if h : S.Nonempty then leaf h.choose else 0

theorem slotRoll_def (S : Finset α) :
    slotRoll leaf op S =
      if 2 ≤ S.card then
        op (fun A => if A ⊂ S then slotRoll leaf op A else 0) S
      else if h : S.Nonempty then leaf h.choose else 0 := by
  conv => lhs; rw [slotRoll, WellFounded.fix_eq]
  rfl

theorem slotRoll_empty : slotRoll leaf op ∅ = 0 := by
  rw [slotRoll_def]; simp

theorem slotRoll_singleton (a : α) : slotRoll leaf op {a} = leaf a := by
  rw [slotRoll_def, ite_eq_right (by simp), dite_eq_left (singleton_nonempty _)]
  exact congrArg leaf (mem_singleton.mp (singleton_nonempty a).choose_spec)

theorem slotRoll_step {S : Finset α} (hS : 2 ≤ S.card)
    (dep : ∀ u v, (∀ A, A.Nonempty → A ⊂ S → u A = v A) → op u S = op v S) :
    slotRoll leaf op S = op (slotRoll leaf op) S := by
  rw [slotRoll_def, ite_eq_left hS]
  exact dep _ _ fun _ _ h => ite_eq_left h

end

/-! ## Multilinearity -/

/-- A test for multilinearity: blending the inputs in just one
leaf slot, and leaving the other slots the same, should blend the
answers at any node that depends on that slot (otherwise leave
them unchanged). -/
structure Blend (α R : Type*) where
  slot : α
  s : R
  t : R

namespace Blend

variable {m : Blend α R} {S : Finset α}

section
variable [Add X] [SMul R X] {x y z : X}

def Rel (m : Blend α R) (S : Finset α) (x y z : X) : Prop :=
  if m.slot ∈ S then z = m.s • x + m.t • y else x = z ∧ y = z

theorem rel_of_mem (h : m.slot ∈ S) :
    m.Rel S x y z ↔ z = m.s • x + m.t • y := by rw [Rel, ite_eq_left h]

theorem rel_of_notMem (h : m.slot ∉ S) :
    m.Rel S x y z ↔ x = z ∧ y = z := by rw [Rel, ite_eq_right h]

theorem Rel.map [Add Y] [SMul R Y] (h : m.Rel S x y z) (f : X → Y)
    (hf : f (m.s • x + m.t • y) = m.s • f x + m.t • f y) :
    m.Rel S (f x) (f y) (f z) := by
  by_cases hs : m.slot ∈ S
  · rw [rel_of_mem hs] at h ⊢
    rw [h, hf]
  · rw [rel_of_notMem hs] at h ⊢
    exact ⟨congrArg f h.1, congrArg f h.2⟩

/-- Leaf-wise test relation. -/
def Leaves (m : Blend α R) (x y z : α → X) : Prop :=
  ∀ a, m.Rel {a} (x a) (y a) (z a)

open Function in
theorem leaves_update [DecidableEq α] (m : Blend α R) (f : α → X) (x y : X) :
    m.Leaves (update f m.slot x) (update f m.slot y)
      (update f m.slot (m.s • x + m.t • y)) := by
  intro a
  by_cases h : a = m.slot
  · subst a; simp only [rel_of_mem (mem_singleton_self _), update_self]
  · rw [rel_of_notMem (mt mem_singleton.mp (Ne.symm h))]
    simp [h]

end

section
variable {E : I → Type*} [∀ i, Add (E i)] [∀ i, SMul R (E i)]
  {x y z : ∀ i, E i}

theorem Rel.apply (h : m.Rel S x y z) (i : I) : m.Rel S (x i) (y i) (z i) :=
  h.map (· i) rfl

theorem rel_pi (h : ∀ i, m.Rel S (x i) (y i) (z i)) : m.Rel S x y z := by
  by_cases hs : m.slot ∈ S
  · exact (rel_of_mem hs).mpr (funext fun i => (rel_of_mem hs).mp (h i))
  · exact (rel_of_notMem hs).mpr
      ⟨funext fun i => ((rel_of_notMem hs).mp (h i)).1,
       funext fun i => ((rel_of_notMem hs).mp (h i)).2⟩

end

section
variable [Semiring R] [AddCommMonoid X] [Module R X]

theorem Rel.linear {x y z : X} [AddCommMonoid Y] [Module R Y] (h : m.Rel S x y z)
    (f : X →ₗ[R] Y) : m.Rel S (f x) (f y) (f z) :=
  h.map f (by rw [map_add, map_smul, map_smul])

theorem Rel.sum {s : Finset I} {x y z : I → X} (h : ∀ i ∈ s, m.Rel S (x i) (y i) (z i)) :
    m.Rel S (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  by_cases hs : m.slot ∈ S
  · rw [rel_of_mem hs, Finset.smul_sum, Finset.smul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => (rel_of_mem hs).mp (h i hi)
  · exact (rel_of_notMem hs).mpr
      ⟨sum_congr rfl fun i hi => ((rel_of_notMem hs).mp (h i hi)).1,
       sum_congr rfl fun i hi => ((rel_of_notMem hs).mp (h i hi)).2⟩

theorem rel_zero : m.Rel S (0 : X) 0 0 := by simp [Rel]

end

theorem Rel.smul [Semiring R] [AddCommMonoid X] [Module R X]
    [Monoid K] [DistribMulAction K X] [SMulCommClass K R X]
    {x y z : X} (h : m.Rel S x y z) (k : K) : m.Rel S (k • x) (k • y) (k • z) :=
  h.map (k • ·) (by rw [smul_add, smul_comm k, smul_comm k])

section
variable [Semiring R] [CommSemiring K] [Module R K] [SMulCommClass R K K]

theorem Rel.const_mul {x y z : K} (h : m.Rel S x y z) (c : K) :
    m.Rel S (c * x) (c * y) (c * z) :=
  h.map (c * ·) (by rw [mul_add, mul_smul_comm, mul_smul_comm])

theorem Rel.prod {p : Fin n → Finset α} (hp : IsPart S p)
    {x y z : Fin n → K} (h : ∀ l, m.Rel (p l) (x l) (y l) (z l)) :
    m.Rel S (∏ l, x l) (∏ l, y l) (∏ l, z l) := by
  have inactive (s : Finset (Fin n)) (hs : ∀ l ∈ s, m.slot ∉ p l) :
      (∏ l ∈ s, x l) = ∏ l ∈ s, z l ∧ (∏ l ∈ s, y l) = ∏ l ∈ s, z l :=
    ⟨prod_congr rfl fun l hl => ((rel_of_notMem (hs l hl)).mp (h l)).1,
     prod_congr rfl fun l hl => ((rel_of_notMem (hs l hl)).mp (h l)).2⟩
  by_cases hs : m.slot ∈ S
  · obtain ⟨l, hl, huniq⟩ := hp.existsUnique hs
    obtain ⟨ex, ey⟩ := inactive (univ.erase l)
      fun j hj hj' => (mem_erase.mp hj).1 (huniq j hj')
    rw [← prod_erase_mul _ x (mem_univ l), ← prod_erase_mul _ y (mem_univ l),
      ← prod_erase_mul _ z (mem_univ l), ex, ey]
    exact Rel.const_mul ((rel_of_mem hs).mpr ((rel_of_mem hl).mp (h l))) _
  · exact (rel_of_notMem hs).mpr (inactive _ fun l _ hl => hs (hp.subset _ hl))

/-- Propagate multilinearity through mixing. -/
theorem Rel.mix [Fintype α] [Fintype I] (T : Table I J K) (w : Weight α K)
    {x y z : Finset α → I → K}
    (h : ∀ A, A.Nonempty → A ⊂ S → m.Rel A (x A) (y A) (z A)) :
    m.Rel S (mix T x S w) (mix T y S w) (mix T z S w) := by
  refine rel_pi fun j => Rel.sum fun n hn => Rel.sum fun p hp =>
    Rel.sum fun i _ => Rel.const_mul ?_ _
  replace hp := mem_parts.mp hp
  exact Rel.prod hp fun l =>
    (h _ (hp.nonempty _) (hp.ssubset (mem_Icc.mp hn).1 _)).apply _

end

end Blend

/-- Multilinear in the slots in `S` and insensitive to individual changes
outside. -/
def SlotLinear (R : Type*) [Add X] [SMul R X] [Add Y] [SMul R Y]
    (S : Finset α) (f : (α → X) → Y) : Prop :=
  ∀ m : Blend α R, ∀ x y z, m.Leaves x y z → m.Rel S (f x) (f y) (f z)

namespace SlotLinear

open Function

variable [Semiring R] [AddCommMonoid X] [AddCommMonoid Y] [Module R X] [Module R Y]
  {S : Finset α} {f : (α → X) → Y}

section
variable [DecidableEq α] {a : α}

theorem update_of_notMem (h : SlotLinear R S f) (ha : a ∉ S)
    (u : α → X) (x : X) : f (update u a x) = f u := by
  obtain ⟨e, e'⟩ := (Blend.rel_of_notMem (m := ⟨a, (0 : R), 0⟩) ha).mp
    (h _ _ _ _ (Blend.leaves_update _ u x (u a)))
  simpa only [update_eq_self] using e.trans e'.symm

theorem update_mix (h : SlotLinear R S f) (ha : a ∈ S) (u : α → X)
    (s t : R) (x y : X) :
    f (update u a (s • x + t • y)) =
      s • f (update u a x) + t • f (update u a y) :=
  (Blend.rel_of_mem (m := ⟨a, s, t⟩) ha).mp
    (h _ _ _ _ (Blend.leaves_update _ u x y))

theorem update_add (h : SlotLinear R S f) (ha : a ∈ S) (u : α → X) (x y : X) :
    f (update u a (x + y)) = f (update u a x) + f (update u a y) := by
  simpa only [one_smul] using h.update_mix ha u 1 1 x y

theorem update_smul (h : SlotLinear R S f) (ha : a ∈ S) (u : α → X) (c : R) (x : X) :
    f (update u a (c • x)) = c • f (update u a x) := by
  simpa only [zero_smul, add_zero] using h.update_mix ha u c 0 x x

end

def bundled [Fintype α] (h : SlotLinear R univ f) :
    MultilinearMap R (fun _ : α => X) Y where
  toFun := f
  map_update_add' u a := h.update_add (mem_univ a) u
  map_update_smul' u a := h.update_smul (mem_univ a) u

theorem bundled_apply [Fintype α] (h : SlotLinear R univ f) (u : α → X) :
    h.bundled u = f u := rfl

end SlotLinear

/-! ## Jet coordinates -/

/-- Which component of a 2-jet (before indexing the range space). -/
inductive Index
  | val
  | d (i : Fin 4)
  | dd (i j : Fin 4)
  deriving DecidableEq, Fintype

def order : Index → ℕ
  | .val => 0
  | .d _ => 1
  | .dd _ _ => 2

abbrev JetIx (I : Type*) := Index × I

def jetProj (k : Index) (v : Jet2 X) : X :=
  match k with
  | .val => v.1.1
  | .d i => v.1.2 i
  | .dd i j => v.2 i j

def coords (v : Jet2 (I → K)) (i : JetIx I) : K := jetProj i.1 v i.2

def uncoords (f : JetIx I → K) : Jet2 (I → K) :=
  (((fun i => f (.val, i)), fun j i => f (.d j, i)), fun j k i => f (.dd j k, i))

theorem uncoords_coords (v : Jet2 (I → K)) : uncoords (coords v) = v := rfl

theorem coords_uncoords (f : JetIx I → K) : coords (uncoords f) = f := by
  funext ⟨k, i⟩; cases k <;> rfl

theorem coords_add [Add K] (v w : Jet2 (I → K)) :
    coords (v + w) = coords v + coords w := by
  funext ⟨k, i⟩; cases k <;> rfl

theorem coords_smul [SMul R K] (c : R) (v : Jet2 (I → K)) :
    coords (c • v) = c • coords v := by
  funext ⟨k, i⟩; cases k <;> rfl

def coordsEquiv (R : Type*) [Semiring R] [AddCommMonoid K] [Module R K] :
    Jet2 (I → K) ≃ₗ[R] (JetIx I → K) where
  toFun := coords
  invFun := uncoords
  left_inv := uncoords_coords
  right_inv := coords_uncoords
  map_add' := coords_add
  map_smul' := coords_smul

/-- Total derivative count of a jet monomial. -/
def jetDegree (i : Fin n → JetIx I) : ℕ := ∑ j, order (i j).1

def coordsL [Fintype I] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] :
    Jet2 (I → K) ≃L[ℝ] (JetIx I → K) :=
  (coordsEquiv ℝ).toContinuousLinearEquiv

def jetBasis (K : Type*) [Zero K] [One K] (i : JetIx I) : Jet2 (I → K) :=
  uncoords (Pi.single i 1)

theorem coords_jetBasis [Zero K] [One K] [DecidableEq I] (i : JetIx I) :
    coords (jetBasis K i) = Pi.single i 1 := by
  rw [jetBasis, coords_uncoords]
  funext j
  by_cases h : j = i <;> simp [h]

theorem sum_jetBasis [Fintype I] [Semiring K] (v : Jet2 (I → K)) :
    ∑ i : JetIx I, coords v i • jetBasis K i = v := by
  apply (coordsEquiv K).injective
  simp only [map_sum, map_smul]
  change ∑ i, coords v i • coords (jetBasis K i) = coords v
  simp only [coords_jetBasis, ← Pi.single_smul, smul_eq_mul, mul_one]
  funext j
  rw [Finset.sum_apply, sum_pi_single, ite_eq_left (mem_univ _)]

/-! ## Wave Taylor coefficients -/

section
variable [Fintype I] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (F : Form P I) (z : P × Jet2 (I → ℝ))

/-- Taylor coefficients as *sources*, i.e., for minus the residual,
with parameters frozen. -/
def taylor : Table (JetIx I) I ℝ :=
  fun n i => -(n.factorial : ℝ)⁻¹ •
    iteratedFDeriv ℝ n F.resid z (fun l => (0, jetBasis ℝ (i l)))

theorem taylor_eval (v : Fin n → Jet2 (I → ℝ)) :
    ∑ i, (∏ l, coords (v l) (i l)) • taylor F z n i =
      -(n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n F.resid z (fun l => (0, v l)) := by
  have hv : (fun l => ((0 : P), v l)) =
      fun l => ∑ j, coords (v l) j • ((0 : P), jetBasis ℝ j) := by
    funext l
    apply Prod.ext
    · simp [Prod.fst_sum]
    · rw [Prod.snd_sum]; exact (sum_jetBasis (v l)).symm
  rw [hv, ContinuousMultilinearMap.map_sum, Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [taylor, ContinuousMultilinearMap.map_smul_univ, smul_comm]

theorem mix_taylor [Fintype α] (v : Finset α → Jet2 (I → ℝ))
    (S : Finset α) (w : Weight α ℝ) :
    mix (taylor F z) (fun A => coords (v A)) S w =
      ∑ n ∈ Icc 2 S.card, ∑ p ∈ parts S n,
        w n p • (-(n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n F.resid z
          (fun l => (0, v (p l)))) := by
  simp_rw [← taylor_eval F z, Finset.smul_sum]
  funext j
  simp only [mix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun n _ => sum_congr rfl fun p _ => sum_congr rfl fun i _ => ?_
  rw [mul_assoc, mul_comm (taylor F z n i j)]

theorem iterated_eval_cd [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {x : X} (hf : ContDiffAt ℝ ∞ f x) (v : Fin n → X) :
    ContDiffAt ℝ ∞ (fun y => iteratedFDeriv ℝ n f y v) x :=
  (ContinuousMultilinearMap.apply ℝ _ Y v).contDiff.comp_contDiffAt x
    (hf.iteratedFDeriv_right (m := ∞) (i := n) (by exact_mod_cast le_top (α := ℕ∞)))

theorem taylor_cd (h : F.smoothAt (z.1, z.2.1.1)) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun z => taylor F z n) z :=
  contDiffAt_pi.mpr fun i => (contDiffAt_const (c := -(n.factorial : ℝ)⁻¹)).smul
    (iterated_eval_cd h.resid (fun l => (0, jetBasis ℝ (i l))))

end

/-! ## Quartic symbol -/

def fourierFactor (ζ : V 4) : Index → ℂ
  | .val => 1
  | .d i => Complex.I * (ζ i : ℂ)
  | .dd i j => -(ζ i : ℂ) * (ζ j : ℂ)

/-- Jet of a single Fourier mode. -/
def fourier (ζ : V 4) (h : I → ℂ) (i : JetIx I) : ℂ :=
  fourierFactor ζ i.1 * h i.2

def freq (k : α → V 4) (S : Finset α) : V 4 :=
  ∑ i ∈ S, k i

/-- Principal part: exactly two derivatives in total. -/
def tick (T : Table (JetIx I) I ℝ) : Table (JetIx I) I ℂ :=
  fun n i j => if jetDegree i = 2 then (T n i j : ℂ) else 0

def hasTriple (p : Fin n → Finset α) : Prop := ∃ l, (p l).card = 3

/-- In the write symbol, pick out the terms with a child of size
three. -/
def cut (write : Bool) : Weight α ℂ :=
  if write then fun _ p => if hasTriple p then 1 else 0
  else 1

theorem cut_false : cut false = (1 : Weight α ℂ) := rfl

/-- Standard denominators of the quartic calculation.
`l` is unused in logic mode. In write mode, it encodes the
first-order total mismatch, for the pole denominator. -/
def denom (a : Mat 4 4) (k : α → V 4) (write : Bool) (l : V 4) (S : Finset α) : ℝ :=
  if write = true ∧ S.card = 3 then 2 * bil a (freq k S) l
  else bil a (freq k S) (freq k S)

section
variable [Fintype α] [Fintype I] (T : Table (JetIx I) I ℝ)
  (k : α → V 4) (den : Finset α → ℝ)

/-- Principal nonlinear mixed source at a slot node. -/
def src (u : Finset α → I → ℂ) (S : Finset α) (w : Weight α ℂ) : I → ℂ :=
  mix (tick T) (fun A => fourier (freq k A) (u A)) S w

/-- Recursion from the leaves, dividing the mixed source at each
internal node by the given denominator. -/
def amp (h : α → I → ℂ) : Finset α → I → ℂ :=
  slotRoll h (fun u S => (den S)⁻¹ • src T k u S 1)

/-- Final coefficient: mixed source, no division at the root.
The Cc4 quartic symbol takes this with slot type `Fin 4`, `T`
from `taylor`, and the corresponding `denom`. -/
def kernel (write : Bool) (h : α → I → ℂ) : I → ℂ :=
  src T k (amp T k den h) univ (cut write)

theorem src_congr_input {u v : Finset α → I → ℂ}
    {S : Finset α} {w : Weight α ℂ}
    (h : ∀ A, A.Nonempty → A ⊂ S → u A = v A) :
    src T k u S w = src T k v S w :=
  mix_congr_input fun A ha hs => congrArg _ (h A ha hs)

theorem amp_singleton (h : α → I → ℂ) (a : α) :
    amp T k den h {a} = h a := slotRoll_singleton _ _ _

theorem amp_step (h : α → I → ℂ) {S : Finset α} (hS : 2 ≤ S.card) :
    amp T k den h S = (den S)⁻¹ • src T k (amp T k den h) S 1 :=
  slotRoll_step h _ hS fun _ _ H => congrArg _ (src_congr_input T k H)

theorem Blend.Rel.src {u v g : Finset α → I → ℂ}
    {S : Finset α} {m : Blend α ℂ} (w : Weight α ℂ)
    (h : ∀ A, A.Nonempty → A ⊂ S → m.Rel A (u A) (v A) (g A)) :
    m.Rel S (src T k u S w) (src T k v S w) (src T k g S w) :=
  Blend.Rel.mix _ _ fun _ ha hs =>
    Blend.rel_pi fun _ => ((h _ ha hs).apply _).const_mul _

theorem amp_slotLinear {S : Finset α} (hS : S.Nonempty) :
    SlotLinear ℂ S (fun h => amp T k den h S) := by
  intro m x y z h
  dsimp only
  induction S, hS using slotInduction with
  | leaf a =>
    rw [amp_singleton, amp_singleton, amp_singleton]
    exact h a
  | step S hs ih =>
    rw [amp_step _ _ _ _ hs, amp_step _ _ _ _ hs, amp_step _ _ _ _ hs]
    exact (Blend.Rel.src T k _ ih).smul _

theorem kernel_slotLinear (write : Bool) :
    SlotLinear ℂ univ (kernel T k den write) :=
  fun m x y z h => Blend.Rel.src _ _ _ fun _ ha _ =>
    amp_slotLinear _ _ _ ha m x y z h

theorem kernel_smul (write : Bool) (c : α → ℂ) (h : α → I → ℂ) :
    kernel T k den write (fun a => c a • h a) = (∏ a, c a) • kernel T k den write h :=
  (kernel_slotLinear T k den write).bundled.map_smul_univ c h

theorem kernel_congr {T T' : Table (JetIx I) I ℝ}
    {k : α → V 4} {den den' : Finset α → ℝ} {write : Bool}
    (hT : ∀ n ∈ Icc 2 (Fintype.card α), tick T n = tick T' n)
    (hd : ∀ S, 2 ≤ S.card → S.card < Fintype.card α → den S = den' S) :
    kernel T k den write = kernel T' k den' write := by
  funext h
  let u := amp T k den h
  let v := amp T' k den' h
  have hs (S : Finset α) (w : Weight α ℂ)
      (h : ∀ A, A.Nonempty → A ⊂ S → u A = v A) :
      src T k u S w = src T' k v S w :=
    mix_congr
      (fun n hn => hT n (Icc_subset_Icc_right (card_le_univ S) hn))
      (fun A ha ha' => congrArg _ (h A ha ha'))
      (fun _ _ _ _ => rfl)
  apply hs
  intro S hne hp
  unfold u v
  induction S, hne using slotInduction with
  | leaf => rw [amp_singleton, amp_singleton]
  | step S hS ih =>
    rw [amp_step _ _ _ _ hS, amp_step _ _ _ _ hS, hd _ hS (card_lt_card hp)]
    exact congrArg _ (hs _ _ fun A ha ha' => ih A ha ha' (ha'.trans hp))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc
