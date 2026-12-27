module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Plan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Codim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas.AtlasMore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete

/-!
# Independent assembly

A closed condition stable under finite joins with an independence condition.
Technique to prove such a condition for strict simplex levels (nonnegative
thresholds): in assembling the generators it suffices to check finite
joins; peel off rows of maximal working depth. Used in two versions:

* The condition that cost is at most a given constant times size, using
  generic independence.
* The condition that reduction is contained in a given local predicate,
  using local independence.

As usual for simplex operations these are in **emitter** order.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory OrderDual

namespace BSD.H.Slot
open SharedCat P2 P2.Count

section
variable {X Y : Type*}
  [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]

def Free {ι : Type} [Fintype ι] (x : ι → X) : Prop :=
  size (⨆ i, x i) = ∑ i, size (x i)

/-- A condition on cuts that survives independent assembly.
`measure` is either the identity or the reduction. -/
structure Assembly (measure : X → Y) (P : X → Prop) : Prop where
  closed : IsClosed {x | P x}
  join {ι : Type} [Fintype ι] (x y : ι → X)
    (le : ∀ i, x i ≤ y i) (free : Free fun i => measure (y i)) :
    (∀ i, P (x i)) → P (⨆ i, x i)

namespace Assembly
variable {measure : X → Y} {P : X → Prop} (h : Assembly measure P)
include h

omit [LengthLattice X] in
lemma bot : P ⊥ := by
  simpa using h.join (fun _ : Empty => ⊥) (fun _ => ⊥) (fun _ => le_rfl)
    (by simp [Free]) nofun

omit [LengthLattice X] in
lemma sup {x y b c : X} (hb : x ≤ b) (hc : y ≤ c)
    (hd : Disjoint (measure b) (measure c)) (hx : P x) (hy : P y) : P (x ⊔ y) := by
  have := h.join (fun t : Bool => cond t x y) (fun t => cond t b c)
    (by rintro (_|_); exact hc; exact hb)
    (by
      rw [Free,iSup_bool_eq,Fintype.sum_bool, ← size_inf_add_size_sup]
      simp [hd.eq_bot])
    (by rintro (_|_); exact hy; exact hx)
  rwa [iSup_bool_eq] at this

/-- Assembly of masked probes in one shade. Ordered by age; splitting masks
commutes with sup. The full-age tests `top` witness independence for every pair
of complementary masks. Test `P` generator-by-generator on all submasks;
then it passes to the join, without any finiteness assumption on the images. -/
lemma masks [CompleteSpace X] {ι M : Type*} [BooleanAlgebra M]
    (age : ι → ℝ) (mask : ι → M) (probe : ι → M → X) (top : M → X)
    (upper : ∀ i m m', m ≤ m' → probe i m ≤ top m')
    (mono : ∀ i j m m', age i ≤ age j → m ≤ m' → probe i m ≤ probe j m')
    (split : ∀ i m m', probe i (m ⊔ m') = probe i m ⊔ probe i m')
    (disj : ∀ m, Disjoint (measure (top m)) (measure (top mᶜ)))
    (gen : ∀ i m, m ≤ mask i → P (probe i m)) :
    P (⨆ i, probe i (mask i)) := by
  classical
  suffices fin : ∀ (s : Finset ι) (m : ι → M), m ≤ mask → P (s.sup fun i => probe i (m i)) from
    h.closed.mem_of_tendsto (tendsto_finset_sup _) (.of_forall fun s => fin s mask le_rfl)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro m hm
    obtain rfl|hs := s.eq_empty_or_nonempty
    · rw [Finset.sup_empty]; exact h.bot
    obtain ⟨i,hi,ha⟩ := s.exists_max_image age hs
    let n := fun j => m j ⊓ (m i)ᶜ
    have eq : (s.sup fun j => probe j (m j)) =
        probe i (m i) ⊔ ((s.erase i).sup fun j => probe j (n j)) := by
      apply le_antisymm
      · refine Finset.sup_le fun j hj => ?_
        obtain rfl|hne := eq_or_ne j i
        · exact le_sup_left
        rw [show m j = m j ⊓ m i ⊔ n j from by simp [n, ← inf_sup_left], split]
        exact sup_le_sup (mono _ _ _ _ (ha j hj) inf_le_right)
          (Finset.le_sup (f := fun j => probe j (n j)) (Finset.mem_erase.mpr ⟨hne,hj⟩))
      · exact sup_le (Finset.le_sup (f := fun j => probe j (m j)) hi)
          (Finset.sup_le fun j hj => (mono j j _ (m j) le_rfl inf_le_left).trans
            (Finset.le_sup (f := fun j => probe j (m j)) (Finset.mem_of_mem_erase hj)))
    rw [eq]
    exact h.sup (upper _ _ _ le_rfl) (Finset.sup_le fun _ _ => upper _ _ _ inf_le_right)
      (disj _) (gen _ _ (hm i)) (ih _ (s.erase_ssubset hi) _ (fun j => inf_le_left.trans (hm j)))

end Assembly
end

section
variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C}

lemma size_eq_codim (x : (Subobject X)ᵒᵈ) : size x = codim x.ofDual :=
  (size_toDual x.ofDual).trans (by rw [size_top, codim])

variable [Length.Complete C]
lemma free_iff {ι : Type} [Fintype ι] (x : ι → (Subobject X)ᵒᵈ) :
    Free x ↔ codim (⨅ i, (x i).ofDual) = ∑ i, codim (x i).ofDual := by
  simp only [Free, size_eq_codim]
  rfl

lemma Free.shrink {ι : Type} [Fintype ι] {x y : ι → (Subobject X)ᵒᵈ}
    (hy : Free y) (h : ∀ i, x i ≤ y i) : Free x :=
  (free_iff x).mpr (codim_iInf_enlarge ((free_iff y).mp hy) h)

end
end BSD.H.Slot

namespace BSD.H2.Atlas
open SharedCat P2 P2.Count H.Slot

variable {L : Type*} [Category* L] [Preadditive L] {V : Type} {wt : V → ℝ}
  (A : Atlas L wt) (v : V) {t : ℝ} {X : L}

lemma ht_iSup {ι : Type} [Fintype ι] (x : ι → A.Emit X) :
    A.ht (⨆ i, x i).ofDual ≤ ∑ i, A.ht (x i).ofDual := by
  classical
  suffices ∀ s : Finset ι, A.ht (s.sup x).ofDual ≤ ∑ i ∈ s, A.ht (x i).ofDual by
    simpa only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_true] using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using (A.ht_top X).le
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (le_trans le_self_add (A.ht_submod (x i).ofDual (s.sup x).ofDual)).trans
      (add_le_add le_rfl ih)

lemma assembly_ht {c : ℝ} (hc : 0 ≤ c) :
    Assembly id (fun x : A.Emit X => A.ht x.ofDual ≤ ENNReal.ofReal (size x * c)) where
  closed := (lowerSemicontinuous_iff_isClosed_epigraph.mp (A.ht_lsc X)).preimage
    (continuous_ofDual.prodMk
      (ENNReal.continuous_ofReal.comp (continuous_size.mul (continuous_const (y := c)))))
  join x _ le free h := by
    rw [show size (⨆ i, x i) = _ from free.shrink le,
      Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (size_nonneg _) hc)]
    exact (A.ht_iSup x).trans (Finset.sum_le_sum (fun i _ => h i))

lemma reduce_mono (ht : 0 ≤ t) : Monotone (A.reduce v t (X := X)) :=
  fun _ _ h => A.red_mono v ht h

lemma size_reduce (ht : 0 ≤ t) (x : A.Emit X) :
    size (A.reduce v t x) = t * size x := by
  simp only [size_eq_codim, codim, reduce, A.len_loc v ht, ofDual_toDual, A.size_red v ht, mul_sub]

lemma reduce_iSup (ht : 0 ≤ t) {ι : Type} [Fintype ι] (x : ι → A.Emit X)
    (h : Free fun i => A.reduce v t (x i)) :
    A.reduce v t (⨆ i, x i) = ⨆ i, A.reduce v t (x i) := by
  symm
  apply eq_of_le_of_size_le (iSup_le fun i => A.reduce_mono v ht (le_iSup x i))
  unfold Free at h
  rw [h]
  simp only [A.size_reduce v ht, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ ht
  simp only [size_eq_codim]
  exact codim_iInf_le _

lemma assembly_reduce (ht : 0 ≤ t) (z : A.LocalEmit v t X) :
    Assembly (A.reduce v t) (fun x => A.reduce v t x ≤ z) where
  closed := by
    apply isClosed_le _ continuous_const
    exact (LipschitzWith.of_dist_le_mul (K := ⟨t,ht⟩)
      (fun x y => A.dist_red v ht x.ofDual y.ofDual)).continuous
  join x _ le free h := (A.reduce_iSup v ht x
    (free.shrink (fun i => A.reduce_mono v ht (le i)))).le.trans (iSup_le h)

/-- Get exact reductions and disjointness for complementary masks.
We will have raw tests `a ≤ reduce x`, `b ≤ reduce y` that together
span the reduction of `x ⊔ y`. -/
lemma reduce_split (ht : 0 ≤ t) {x y : A.Emit X} (hd : Disjoint x y)
    {a b : A.LocalEmit v t X} (ha : a ≤ A.reduce v t x) (hb : b ≤ A.reduce v t y)
    (h : A.reduce v t (x ⊔ y) ≤ a ⊔ b) :
    a = A.reduce v t x ∧ b = A.reduce v t y ∧
      Disjoint (A.reduce v t x) (A.reduce v t y) := by
  have he : size (A.reduce v t (x ⊔ y)) = size (A.reduce v t x) + size (A.reduce v t y) := by
    simp only [A.size_reduce v ht, ← mul_add, ← size_inf_add_size_sup x y, hd.eq_bot,
      size_bot, zero_add]
  have he' := size_inf_add_size_sup a b
  have ht' := size_nonneg (a ⊓ b)
  have ha' := size_mono ha
  have hb' := size_mono hb
  have h' := size_mono h
  obtain rfl := eq_of_le_of_size_le ha (by linarith only [ha',hb',he,he',ht',h'])
  obtain rfl := eq_of_le_of_size_le hb (by linarith only [ha',hb',he,he',ht',h'])
  exact ⟨rfl, rfl, disjoint_iff.mpr (size_eq_zero.mp (by linarith only [he,he',ht',h']))⟩

end BSD.H2.Atlas

end OAI.NumberTheory.BirchSwinnertonDyer
