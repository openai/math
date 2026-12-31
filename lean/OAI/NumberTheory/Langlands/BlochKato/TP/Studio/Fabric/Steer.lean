module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Stock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Nano

/-!
# Stocks at linear price

A steering coefficient lets us handle a star slot where the root has
plenty of headroom. A potentially difficult set of sign, debit and corner
inequalities can thus be taken care of once per type of edge.

The price needed at the root is bounded by `c * W` when all (signed)
leaf deficits are at most `W`, for any `W ≥ 1`.

The coefficient may depend on the star; `c ≪ₙ 1` is often all that's
needed. Then for each fixed star, deficits infinitesimal compared with a
sufficiently large root budget can be ignored.

Or the coefficient can be set uniformly across a whole family; then one
price works for all stars with a given bound on deficits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

variable {R P S B : Type} [Ring R]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [CommRing B] [Lattice B] [IsOrderedRing B]
  {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S}

variable (F t a) in
structure Steer (hot : Bool) (x : ℕ) (K : Set (Twist P S))
    (d : Twist P S) (pay : Finset ℕ) (c : B) : Prop where
  stock : ∀ {W : B}, 1 ≤ W → F.Stock t a hot Set.univ (fun _ => -W) x K d pay pay (c * W)

variable {hot : Bool} {x : ℕ}
  {K : Set (Twist P S)} {d : Twist P S} {pay : Finset ℕ} {c : B}

namespace Steer

omit [IsOrderedRing B] in
lemma nil (ok : t.OK) : F.Steer t a hot x ∅ 0 ∅ 0 := by
  refine ⟨fun _ => ?_⟩
  rw [zero_mul]
  exact .nil ok

variable (h : F.Steer t a hot x K d pay c)
include h

lemma mono {z} (hz : c ≤ z) : F.Steer t a hot x K d pay z :=
  ⟨fun hW => (h.stock hW).raise <|
    mul_le_mul_of_nonneg_right hz (zero_le_one.trans hW)⟩

lemma add {L e q c'} (h' : F.Steer t a hot x L e q c') (g : Disjoint pay q) :
    F.Steer t a hot x (K ∪ L) (d + e) (pay ∪ q) (c + c') := by
  refine ⟨fun hW => ?_⟩
  rw [add_mul]
  exact (h.stock hW).add (h'.stock hW) g

lemma add_leaf {k e y c'} (h' : F.Steer t a hot x {k} e {y} c') (g : y ∉ pay) :
    F.Steer t a hot x (insert k K) (d + e) (insert y pay) (c + c') := by
  simpa using h.add h' (Finset.disjoint_singleton_right.mpr g)

omit [IsOrderedRing B] in
lemma tree : LoomTree a (insert x pay) K := (h.stock le_rfl).tree

omit [IsOrderedRing B] in
lemma skirts : Skirts (insert x pay) d := (h.stock le_rfl).skirts

omit [IsOrderedRing B] in
lemma fresh : x ∉ pay := (h.stock le_rfl).fresh

/-- Get stock from a bound on deficits and on price. -/
lemma account {credit : ℕ → B} {W z} (hW : 1 ≤ W)
    (leaf : ∀ i ∈ pay, -credit i ≤ W)
    (budget : c * W ≤ z) :
    F.Stock t a hot Set.univ credit x K d pay pay z :=
  (h.stock hW).mono (Set.subset_univ _)
    (fun i hi _ => neg_le.mp (leaf i hi)) budget

/-- Large budget, comparatively tiny deficits. -/
lemma fund {credit : ℕ → B} {z} (hc : c ≪ₙ 1) (one : 1 ≪ₚ z)
    (leaf : ∀ i ∈ pay, -credit i ≪ₚ z) :
    F.Stock t a hot Set.univ credit x K d pay pay z := by
  have bound (s : Finset ℕ) (hs : s ⊆ pay) :
      ∃ W, 1 ≤ W ∧ W ≪ₚ z ∧ ∀ i ∈ s, -credit i ≤ W := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, le_rfl, one, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨hi,hs⟩ := Finset.insert_subset_iff.mp hs
      obtain ⟨W, hW, hw, he⟩ := ih hs
      refine ⟨W ⊔ -credit i, hW.trans le_sup_left, hw.max_left (leaf i hi), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact le_sup_right
      exact (he j hj).trans le_sup_left
  obtain ⟨W,hW,hw,he⟩ := bound pay Finset.Subset.rfl
  exact h.account hW he (((hc.mul_right_one (zero_le_one.trans hW)).trans_pico hw).le)

end Steer

namespace Stock

lemma plus_free {credit leaves y seamCost leafCost s}
    {z : B}
    (h : F.Stock t a hot Set.univ credit x K d leaves pay (z - seamCost))
    (ok : t.OK) (ne : x ≠ y) (hy : y ∉ leaves)
    (bid : Bid t hot Set.univ x y s seamCost leafCost) (spare : leafCost ≤ credit y) :
    F.Stock t a hot Set.univ credit x K (d + seam x y s) (insert y leaves) pay z := by
  simpa using h.add_free (.free ok ne bid (fun _ => spare)) hy

variable {d₀ : Twist P S} {leaves : Finset ℕ}

/-- With exact headroom on active axes. -/
lemma at_most
    (h : F.Stock t a true Set.univ (headroom t true d₀) x K d leaves pay (headroom t true d₀ x))
    (bounds : F.Bounds t a) (hd : d₀.2 = 0) (Z : Finset ℕ)
    (room : ∀ i ∉ Z, i ≠ x → i ∉ leaves → 0 ≤ headroom t true d₀ i) :
    (F.slot K (d₀ + d)).AtMost Z.card :=
  h.upper bounds d₀ hd Z (Set.subset_univ _) le_rfl (fun _ _ _ => le_rfl) room

lemma at_least
    (h : F.Stock t a false Set.univ (headroom t false d₀) x K d leaves pay (headroom t false d₀ x))
    (bounds : F.Bounds t a) (hd : d₀.2 = 0) (Z : Finset ℕ) (hx : x ∉ Z) (hp : Disjoint pay Z)
    (room : ∀ i ∈ Z, i ∉ leaves → 0 ≤ headroom t false d₀ i) :
    (F.slot K (d₀ + d)).AtLeast (Z.card + 1) := by
  refine h.lower bounds d₀ hd (insert x (pay ∪ Z)) (Set.subset_univ _) _ ?_ le_rfl
    (fun _ _ _ => le_rfl) ?_
  · have fresh : x ∉ pay ∪ Z :=
      fun hm => (Finset.mem_union.mp hm).elim (fun he => h.fresh (h.sub he)) hx
    rw [Finset.card_insert_of_notMem fresh, Finset.card_union_of_disjoint hp]
    omega
  · intro i hi ne hl
    rcases Finset.mem_union.mp ((Finset.mem_insert.mp hi).resolve_left ne) with hi | hi
    · exact (hl (h.sub hi)).elim
    exact room i hi hl

end Stock

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
