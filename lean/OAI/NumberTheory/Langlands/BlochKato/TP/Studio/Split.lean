module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Input

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]

namespace Bed

variable {t : Bed P S B}

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

omit [IsOrderedAddMonoid B] [Turn S] in
lemma OK.split (h : t.OK) {x : B} (hx : 0 ≤ x) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a ⊓ b = 0 ∧ t.pole a = x ∧ t.pole b = x := by
  obtain ⟨b,hb,_,eb⟩ := h.fresh 0 x le_rfl hx
  obtain ⟨a,ha,hab,ea⟩ := h.fresh b x hb hx
  exact ⟨a,b,ha,hb,hab,ea,eb⟩

local notation "D" => Twist P S

omit [IsOrderedAddMonoid B] in
lemma OK.debts (h : t.OK) (d : D) : {i | ¬0 ≤ t.w d i}.Finite := by
  refine (h.calm.union (t.shift d).support.finite_toSet).subset ?_
  intro i hi
  contrapose! hi
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe,
    Finsupp.mem_support_iff, not_or, not_not] at hi
  simpa [w, hi.2] using (h.rug_nonneg i).trans hi.1

/-- Reduce `M` along unary splittings to a target width region on `U`. -/
lemma OK.liftWide (h : t.OK) (M : D → Prop)
    (step : ∀ d i a b, 0 ≤ a → 0 ≤ b → a ⊓ b = 0 →
      M (d + mark i a) → M (d + mark i b) → M (d + mark i a + mark i b) → M d)
    (d : D) (U : Set ℕ) (f : ℕ → B) (hf : {i ∈ U | ¬f i ≤ t.w d i}.Finite)
    (done : ∀ e : D, e.2 = d.2 → (∀ i ∉ U, t.w e i = t.w d i) →
      (∀ i ∈ U, f i ≤ t.w e i) → M e) : M d := by
  suffices H : ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ U → ∀ e : D, e.2 = d.2 →
      (∀ i ∉ U, t.w e i = t.w d i) →
      (∀ i ∈ U, i ∉ s → f i ≤ t.w e i) → M e by
    refine H hf.toFinset ?_ d rfl (fun _ _ => rfl) ?_
    · rw [Set.Finite.coe_toFinset]; exact fun _ a => a.1
    · intro i hi; simp [hi]
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ e he out inside => done e he out (by simpa using inside)
  | @insert i s _ ih =>
    intro hu e he out inside
    have hi : i ∈ U := hu (Finset.mem_insert_self ..)
    specialize ih (fun _ hs => hu (Finset.mem_insert_of_mem hs))
    let m := (f i - t.w e i) ⊔ 0
    have go (a) (ha : m ≤ t.pole a) : M (e + mark i a) := by
      refine ih _ (by simp [he]) ?_ ?_
      · intro j hj
        have : j ≠ i := by rintro rfl; exact hj hi
        simpa [w_add, this] using out j hj
      · intro j hj js
        by_cases hji : j = i
        · subst j
          simp only [w_add, shift_mark, Finsupp.single_eq_same]
          exact sub_le_iff_le_add'.mp (le_sup_left.trans ha)
        · simpa [w_add, hji] using inside j hj (by simp [hji, js])
    obtain ⟨a,b,ha,hb,hab,ea,eb⟩ := h.split (x := m) le_sup_right
    refine step e i a b ha hb hab (go a ea.ge) (go b eb.ge) ?_
    rw [add_assoc, ← map_add]
    apply go
    rw [map_add, ea, eb]
    exact le_add_of_nonneg_right le_sup_right

end Bed

namespace Bar

variable {t : Bar P S B}

local notation "D" => Twist P S

/-- Packet induction compares with twists already null on one more chosen pair, and
unchanged elsewhere (unary adjustments allowed). -/
def Older (t : Bar P S B) (d : D) (r : Pair) (e : D) : Prop :=
  e.2 r ∈ t.null ∧ ∀ s, s ≠ r → e.2 s = d.2 s

section
omit [Lattice P] [IsOrderedAddMonoid P] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [Lattice B] [IsOrderedAddMonoid B]

lemma less_packets (t : Bar P S B) (M : D → Prop)
    (base : ∀ d, t.Null d → M d)
    (step : ∀ d r, (∀ e, t.Older d r e → M e) → M d) : ∀ d, M d := by
  suffices H : ∀ s : Finset Pair, ∀ d : D, (∀ r ∉ s, d.2 r ∈ t.null) → M d by
    intro d
    apply H d.2.support d
    intro r hr
    rw [Finsupp.notMem_support_iff.mp hr]
    exact t.null.zero_mem
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun d h => base d (by simpa [Null] using h)
  | @insert r s _ ih =>
    intro d hd
    refine step d r fun e he => ih e fun a ha => ?_
    by_cases h : a = r
    · exact h ▸ he.1
    · rw [he.2 a h]
      exact hd a (by simp [h,ha])

lemma Older.congr {d e f : D} {r : Pair} (h : t.Older d r e) (ef : e.2 = f.2) :
    t.Older d r f := by
  unfold Older
  rw [← ef]
  exact h

lemma older_add {d : D} {r : Pair} {p : S} (h : d.2 r + p ∈ t.null) :
    t.Older d r (d + stitch r p) :=
  ⟨by simpa, fun s hs => by simp [hs]⟩

lemma older_sub {d : D} {r : Pair} {p : S} (h : p - d.2 r ∈ t.null) :
    t.Older d r (d - stitch r p) := by
  rw [sub_eq_add_neg, ← map_neg]
  apply older_add
  rw [← sub_eq_add_neg]; simpa using t.null.neg_mem h

end

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B] in
lemma OK.arms (ok : t.OK) (x : S) :
    ∃ p q u v, t.Arms p q ∧ t.Piece x p u ∧ t.Piece x q v := by
  obtain ⟨b,hb,bx⟩ := ok.bed.cover x
  obtain ⟨p,q,u,v,pq,hu,hv,-⟩ := ok.exchange hb bx
  exact ⟨p,q,u,v,pq,hu,hv⟩

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
/-- All twists obtained by splitting from high twists. -/
lemma OK.induct (ok : t.OK) (M : D → Prop)
    (high : ∀ d, t.High d → M d)
    (unary : ∀ d i a b, 0 ≤ a → 0 ≤ b → a ⊓ b = 0 →
      M (d + mark i a) → M (d + mark i b) → M d)
    (pair : ∀ d r p q u v, t.Arms p q → 0 ≤ u → u ≤ p → 0 ≤ v → v ≤ q →
      M (d + stitch r u) → M (d + stitch r v) → M d) : ∀ d, M d := by
  apply t.less_packets
  · intro d hd
    refine ok.bed.liftWide M ?_ d Set.univ (fun _ => 0) (by simpa using ok.bed.debts d) ?_
    · exact fun d i a b ha hb hab h k _ => unary d i a b ha hb hab h k
    · intro e he _ hw
      exact high _ ⟨fun r => he.symm ▸ hd r, fun i => hw i (Set.mem_univ _)⟩
  · intro d r ih
    obtain ⟨p,q,u,v,pq,hu,hv⟩ := ok.arms (-d.2 r)
    refine pair d r p q u v pq hu.nonneg hu.le hv.nonneg hv.le
      (ih _ (older_add ?_)) (ih _ (older_add ?_))
    · rw [add_comm]; simpa using hu.packet
    · rw [add_comm]; simpa using hv.packet

end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
