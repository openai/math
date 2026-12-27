module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.EventsDefs
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Event systems determined by generators

* Finite unions and intersections.
* `genInduction` for sets of a generated measurable space, suited to events: empty, basic,
  complement, intersection, increasing union.
* `IsCountablyAdditive.ext`: agree on generators ➜ equal.
* Countable additivity and `HasSum`.
* Extending commutation from generators; approximation in topological ring.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped Function
open MeasurableSpace

open Set Filter Topology

namespace BSD.SharedCat.Events

variable {X Y Z : Type*} {m : MeasurableSpace X} {mY : MeasurableSpace Y} [MeasurableSpace Z]
variable {R S T : Type*} [Ring R] [Ring S] [Ring T]
variable (E : Events X R) {s t : Set X}

variable {ι : Type*}

theorem biUnion_finset (I : Finset ι) {f : ι → Set X}
    (hf : ∀ i ∈ I, MeasurableSet (f i)) (hd : (I : Set ι).PairwiseDisjoint f) :
    E (⋃ i ∈ I, f i) = ∑ i ∈ I, E (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
      rw [Finset.forall_mem_insert] at hf
      rw [Finset.coe_insert, pairwiseDisjoint_insert_of_notMem (show i ∉ (I : Set ι) from hi)] at hd
      rw [Finset.set_biUnion_insert, Finset.sum_insert hi, ← ih hf.2 hd.1]
      apply E.union_of_disjoint hf.1 (I.measurableSet_biUnion hf.2)
      simp only [disjoint_iUnion_right]; exact hd.2

theorem biInter_finset (I : Finset ι) {f : ι → Set X}
    (hf : ∀ i ∈ I, MeasurableSet (f i)) :
    E (⋂ i ∈ I, f i) = I.noncommProd (fun i => E (f i)) (fun _ _ _ _ _ => E.commute _ _) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
      rw [Finset.forall_mem_insert] at hf
      rw [Finset.set_biInter_insert, Finset.noncommProd_insert_of_notMem _ _ _ _ hi,
        E.inter hf.1 (I.measurableSet_biInter hf.2), ih hf.2]

theorem iUnion_fintype [Fintype ι] {f : ι → Set X} (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Disjoint on f)) :
    E (⋃ i, f i) = ∑ i, E (f i) := by
  simpa using E.biUnion_finset Finset.univ (fun i _ => hf i) (fun _ _ _ _ hij => hd hij)

theorem iInter_fintype [Fintype ι] {f : ι → Set X} (hf : ∀ i, MeasurableSet (f i)) :
    E (⋂ i, f i) =
      Finset.univ.noncommProd (fun i => E (f i)) (fun _ _ _ _ _ => E.commute _ _) := by
  simpa using E.biInter_finset Finset.univ (fun i _ => hf i)

variable {G : Set (Set X)}

/-- Induction principle for a generated measurable space. Use as
`induction s, hs using genInduction hG with ...`. -/
theorem genInduction {P : (s : Set X) → MeasurableSet s → Prop}
    (hG : m = generateFrom G)
    (empty : P ∅ .empty)
    (basic : ∀ s ∈ G, ∀ hs, P s hs)
    (compl : ∀ s (hs : MeasurableSet s), P s hs → P sᶜ hs.compl)
    (inter : ∀ s t (hs : MeasurableSet s) (ht : MeasurableSet t),
      P s hs → P t ht → P (s ∩ t) (hs.inter ht))
    (iUnion : ∀ f : ℕ → Set X, Monotone f → ∀ hf : ∀ i, MeasurableSet (f i),
      (∀ i, P (f i) (hf i)) → P (⋃ i, f i) (.iUnion hf)) :
    ∀ s hs, P s hs := by
  subst m
  let := generateFrom G
  refine generateFrom_induction _ P basic empty compl ?_
  intro f hf ih
  have ha : ∀ i, MeasurableSet (accumulate f i) := fun i => .iUnion fun j => .iUnion fun _ => hf j
  have hp : ∀ i, P _ (ha i) := by
    intro i
    induction i with
    | zero => simpa using ih 0
    | succ i ih' =>
      have h := compl _ _ (inter _ _ _ _ (compl _ _ ih') (compl _ _ (ih (i + 1))))
      simpa [compl_inter, accumulate_succ] using h
  simpa only [iUnion_accumulate] using iUnion _ monotone_accumulate ha hp

variable {E} [TopologicalSpace R]

/-- If two countably additive event systems agree on generators, they agree everywhere.
No π-system or topological ring assumption. -/
theorem IsCountablyAdditive.ext [T2Space R] {F : Events X R}
    (hE : E.IsCountablyAdditive) (hF : F.IsCountablyAdditive)
    (hG : m = generateFrom G) (h : ∀ s ∈ G, E s = F s) : E = F := by
  ext s hs
  induction s, hs using genInduction hG with
  | empty => simp
  | basic s hs => exact h s hs
  | compl s hs ih => rw [E.compl hs, F.compl hs, ih]
  | inter s t hs ht ih jh => rw [E.inter hs ht, F.inter hs ht, ih, jh]
  | iUnion f hm hf ih =>
    exact tendsto_nhds_unique ((hE hf hm).congr ih) (hF hf hm)

namespace IsCountablyAdditive

theorem all (hE : E.IsCountablyAdditive) (hG : m = generateFrom G)
    (P : R → Prop) (zero : P 0) (basic : ∀ s ∈ G, P (E s))
    (compl : ∀ a, P a → P (1 - a)) (mul : ∀ a b, P a → P b → P (a * b))
    (limit : ∀ (a : ℕ → R) b, Tendsto a atTop (𝓝 b) → (∀ i, P (a i)) → P b) :
    ∀ s, P (E s) := by
  intro s
  by_cases hs : MeasurableSet s
  · induction s, hs using genInduction hG with
    | empty => rwa [E.empty]
    | basic s hs => exact basic s hs
    | compl s hs ih => rw [E.compl hs]; exact compl _ ih
    | inter s t hs ht ih jh => rw [E.inter hs ht]; exact mul _ _ ih jh
    | iUnion f hm hf ih => exact limit _ _ (hE hf hm) ih
  · rwa [E.not_measurable hs]

section

variable [T2Space R] [SeparatelyContinuousMul R]

theorem commutesWith (hE : E.IsCountablyAdditive) (hG : m = generateFrom G)
    {a : R} (h : ∀ s ∈ G, Commute (E s) a) : E.CommutesWith a := by
  refine hE.all hG (fun b => Commute b a) (.zero_left a) h
    (fun _ => (Commute.one_left a).sub_left) (fun _ _ => Commute.mul_left) ?_
  intro f b ht ih
  show b * a = a * b
  exact tendsto_nhds_unique ((ht.mul_const a).congr fun i => (ih i).eq) (ht.const_mul a)

theorem commutes {F : Events Y R} {H : Set (Set Y)}
    (hE : E.IsCountablyAdditive) (hF : F.IsCountablyAdditive)
    (hG : m = generateFrom G) (hH : mY = generateFrom H)
    (h : ∀ s ∈ G, ∀ t ∈ H, Commute (E s) (F t)) :
    E.Commutes F :=
  fun s t => hE.commutesWith hG (fun x hx =>
    (hF.commutesWith hH (fun y hy => (h x hx y hy).symm) t).symm) s

end

/-- Events can be approximated by events from a generating Boolean algebra. -/
theorem mem_closure [SeparatelyContinuousMul R] [ContinuousSub R]
    (hE : E.IsCountablyAdditive) (hG : m = generateFrom G)
    (hempty : ∅ ∈ G) (hc : ∀ s ∈ G, sᶜ ∈ G)
    (hi : ∀ s ∈ G, ∀ t ∈ G, s ∩ t ∈ G) :
    ∀ s, E s ∈ closure (E '' G) := by
  have hm : ∀ s ∈ G, MeasurableSet s := fun _ hs => hG ▸ measurableSet_generateFrom hs
  refine hE.all hG (fun a => a ∈ closure (E '' G)) (subset_closure ⟨∅, hempty, E.empty⟩)
    (fun s hs => subset_closure ⟨s, hs, rfl⟩) ?_ ?_
    (fun _ _ ht ha => isClosed_closure.mem_of_tendsto ht (Eventually.of_forall ha))
  · intro a ha
    apply map_mem_closure (continuous_const.sub continuous_id) ha
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, hc _ hs, E.compl (hm _ hs)⟩
  · intro a b ha hb
    rw [← closure_closure]
    apply map_mem_closure (continuous_id.mul_const b) ha
    rintro _ ⟨s, hs, rfl⟩
    apply map_mem_closure (continuous_id.const_mul (E s)) hb
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, hi _ hs _ ht, E.inter (hm _ hs) (hm _ ht)⟩


/-! ### Countable unions and series -/

/-- Convergence for a monotone family indexed by a countable preorder (even just having
countably generated `atTop`). -/
theorem tendsto_iUnion (hE : E.IsCountablyAdditive)
    [Preorder ι] [IsCountablyGenerated (atTop : Filter ι)]
    {f : ι → Set X} (hf : ∀ i, MeasurableSet (f i)) (hm : Monotone f) :
    Tendsto (fun i => E (f i)) atTop (𝓝 (E (⋃ i, f i))) := by
  apply tendsto_of_subseq_tendsto
  intro g hg
  have h : ∀ n, ∃ k > n, g n ≤ g k := fun n =>
    ((eventually_gt_atTop n).and (hg.eventually (eventually_ge_atTop (g n)))).exists
  choose k hk hk' using h
  let φ : ℕ → ℕ := Nat.rec 0 fun _ i => k i
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun _ => hk _
  have hmono : Monotone (g ∘ φ) := monotone_nat_of_le_succ fun _ => hk' _
  have eq : (⋃ i, f ((g ∘ φ) i)) = ⋃ i, f i := by
    refine le_antisymm (iUnion_subset fun _ => subset_iUnion _ _) (iUnion_subset fun i => ?_)
    obtain ⟨j, hj⟩ := ((hg.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop i)).exists
    exact subset_iUnion_of_subset j (hm hj)
  use φ
  rw [← eq]
  exact hE (fun _ => hf _) (hm.comp hmono)

theorem tendsto_iInter [ContinuousSub R] (hE : E.IsCountablyAdditive)
    [Preorder ι] [Countable ι] {f : ι → Set X} (hf : ∀ i, MeasurableSet (f i))
    (hm : Antitone f) :
    Tendsto (fun i => E (f i)) atTop (𝓝 (E (⋂ i, f i))) := by
  have ht := hE.tendsto_iUnion (fun i => (hf i).compl)
    (fun _ _ hij => compl_le_compl (hm hij))
  rw [← compl_compl (⋂ i, f i), E.compl (.compl (.iInter hf)), compl_iInter]
  refine (tendsto_const_nhds.sub ht).congr fun i => ?_
  rw [E.compl (hf _), sub_sub_cancel]

theorem tendsto_biUnion_finset (hE : E.IsCountablyAdditive)
    [Countable ι] {f : ι → Set X} (hf : ∀ i, MeasurableSet (f i)) :
    Tendsto (fun I : Finset ι => E (⋃ i ∈ I, f i)) atTop (𝓝 (E (⋃ i, f i))) := by
  have eq : (⋃ I : Finset ι, ⋃ i ∈ I, f i) = ⋃ i, f i := by
    refine le_antisymm (iUnion_subset fun _ => iUnion₂_subset fun _ _ => subset_iUnion _ _)
      (iUnion_subset fun i => ?_)
    exact subset_iUnion_of_subset {i} (by simp)
  rw [← eq]
  refine hE.tendsto_iUnion (fun I => I.measurableSet_biUnion (fun i _ => hf i)) ?_
  exact fun _ _ h => biUnion_subset_biUnion_left h

theorem hasSum (hE : E.IsCountablyAdditive) [Countable ι]
    {f : ι → Set X} (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f)) :
    HasSum (fun i => E (f i)) (E (⋃ i, f i)) :=
  (hE.tendsto_biUnion_finset hf).congr fun I =>
    E.biUnion_finset I (fun i _ => hf i) (fun _ _ _ _ hij => hd hij)

theorem iUnion (hE : E.IsCountablyAdditive) [T2Space R] [Countable ι]
    {f : ι → Set X} (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f)) :
    E (⋃ i, f i) = ∑' i, E (f i) := (hE.hasSum hf hd).tsum_eq.symm

end IsCountablyAdditive

theorem isCountablyAdditive_iff_hasSum :
    E.IsCountablyAdditive ↔ ∀ f : ℕ → Set X, (∀ i, MeasurableSet (f i)) →
      Pairwise (Disjoint on f) → HasSum (fun i => E (f i)) (E (⋃ i, f i)) := by
  refine ⟨fun h _ => h.hasSum, ?_⟩
  intro h f hf hm
  have ht := MeasurableSet.disjointed hf
  have hd := disjoint_disjointed f
  rw [← iUnion_disjointed]
  refine ((h _ ht hd).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun i => ?_
  have he := E.biUnion_finset (Finset.range (i + 1)) (fun j _ => ht j)
    (fun _ _ _ _ hij => hd hij)
  rw [biUnion_range_succ_disjointed, hm.partialSups_eq] at he
  exact he.symm

theorem isCountablyAdditive_iff_empty [ContinuousSub R] :
    E.IsCountablyAdditive ↔ ∀ f : ℕ → Set X, (∀ i, MeasurableSet (f i)) → Antitone f →
      (⋂ i, f i) = ∅ → Tendsto (fun i => E (f i)) atTop (𝓝 0) := by
  constructor
  · intro h f hf hm he
    simpa [he] using h.tendsto_iInter hf hm
  intro h f hf hm
  let s := ⋃ i, f i
  have hs : MeasurableSet s := .iUnion hf
  have hd := h _ (fun i => hs.diff (hf i))
    (fun _ _ hij => sdiff_subset_sdiff_right (hm hij)) (by rw [← sdiff_iUnion, Set.sdiff_self])
  rw [← sub_zero (E s)]
  refine (tendsto_const_nhds.sub hd).congr fun i => ?_
  rw [E.sdiff_of_subset (hf i) hs (subset_iUnion _ _), sub_sub_cancel]

namespace IsCountablyAdditive

variable [T2Space R] [SeparatelyContinuousMul R]
variable [Countable ι] {f : ι → Set X} {a b : R}

/-- Left actions agree on the union if they agree piecewise. -/
theorem mul_iUnion_eq (hE : E.IsCountablyAdditive)
    (hf : ∀ i, MeasurableSet (f i)) (h : ∀ i, a * E (f i) = b * E (f i)) :
    a * E (⋃ i, f i) = b * E (⋃ i, f i) := by
  classical
  have ht := hE.tendsto_biUnion_finset hf
  refine tendsto_nhds_unique ((ht.const_mul a).congr ?_) (ht.const_mul b)
  intro I
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I _ ih =>
    have hI := I.measurableSet_biUnion (fun j _ => hf j)
    rw [Finset.set_biUnion_insert, E.union (hf i) hI, E.inter (hf i) hI, mul_sub, mul_sub,
      mul_add, mul_add, ih, ← mul_assoc, ← mul_assoc b, h]

theorem eq_of_cover (hE : E.IsCountablyAdditive)
    (hf : ∀ i, MeasurableSet (f i)) (hu : (⋃ i, f i) = Set.univ)
    (h : ∀ i, a * E (f i) = b * E (f i)) : a = b := by
  simpa [hu] using hE.mul_iUnion_eq hf h

theorem iUnion_eq_zero (hE : E.IsCountablyAdditive)
    (hf : ∀ i, MeasurableSet (f i)) (h : ∀ i, E (f i) = 0) :
    E (⋃ i, f i) = 0 := by
  simpa using hE.mul_iUnion_eq (a := 1) (b := 0) hf (by simp [h])

end IsCountablyAdditive
end BSD.SharedCat.Events

end OAI.NumberTheory.BirchSwinnertonDyer
