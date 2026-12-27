module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Packets
public import Mathlib.Order.SupIndep


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open OrderDual Set

namespace BSD.SharedCat

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]

lemma size_sup_indep_eq {ι : Type*} {s : Finset ι} {f : ι → X} (h : s.SupIndep f) :
    size (s.sup f) = ∑ i ∈ s, size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs := Finset.subset_insert i s
    rw [Finset.sup_insert, Finset.sum_insert hi, ← ih (h.subset hs),
      ← size_inf_add_size_sup, (h hs (Finset.mem_insert_self ..) hi).eq_bot, size_bot, zero_add]

end BSD.SharedCat

namespace BSD.P2.Tape

open H SharedCat Film

variable {A : Arith} [Shifts A] (T : Tape A) [T.Good]
  {a w : ℝ} {F : Level} {p : Nat.Primes} {D : ℝ} {d : Depth A} {ι : Type}

private lemma indep_tests (hd : d ≤ A.shiftP p D)
    (s : Finset ι) (B : ι → FreqBox) (t : ι → Tint)
    (hw : ∀ i ∈ s, (B i).Active p w)
    (ht : ∀ i ∈ s, ∀ r ⊆ s, i ∉ r → PeriodTest p (B i) r (t i) B t) :
    s.SupIndep (fun i => toDual (d.spec (T.cut w ((B i).pole (t i))))) := by
  classical
  let k := fun i => T.cut w ((B i).pole (t i))
  have rk i : Rational (k i) := T.rational_cut _ (FreqBox.pole_nonneg _ _)
  have rat (r : Finset ι) : Rational (r.inf k) := by
    induction r using Finset.induction_on with
    | empty => rw [Finset.inf_empty]; exact rational_top _
    | insert _ _ _ ih => rw [Finset.inf_insert]; exact (rk _).inf ih
  intro r hr i hi h
  rcases r.eq_empty_or_nonempty with rfl|hne
  · simp
  rw [disjoint_iff]
  change d.spec (k i) ⊔ r.inf (fun j => d.spec (k j)) = ⊤
  have hspan := Depth.sup_spec_eq_top_of_le hd
    (T.spec_span (ht i hi r hr h) hne (hw i hi) D)
  rw [Finset.inf'_eq_inf] at hspan
  refine top_unique (hspan.symm.trans_le (sup_le_sup le_rfl (Finset.le_inf ?_)))
  exact fun j hj => d.spec_mono (rat _) (rk _) (Finset.inf_le hj)

lemma periodPack (hu : F.Unram p) (hd : d ≤ A.shiftP p D)
    (ha : 0 ≤ a) (hw : a * logPeriod p ≤ w)
    (s : Finset ι) (I : ι → Stripe F) (x : ℝ)
    (hx : ∀ i ∈ s, (I i).band ⊆ Ico x (x + logPeriod p))
    (h : (s : Set ι).Pairwise (fun i j => Disjoint (I i).band (I j).band ∨
      ((I i).band = (I j).band ∧ (I i).g ≠ (I j).g))) :
    s.SupIndep (fun i => toDual (d.spec (T.K w (I i) a))) := by
  classical
  rcases ha.eq_or_lt with rfl | ha
  · intro r hr i hi _
    simp
  let b i := (I i).box ha
  let t := s.image b
  let r B := s.filter (fun i => b i = B)
  let g i := (I i).g
  have rows : t.biUnion r = s := by
    ext i
    rw [Finset.mem_biUnion]
    exact ⟨fun ⟨_, _, hi⟩ => (Finset.mem_filter.mp hi).1,
      fun hi => ⟨_, Finset.mem_image_of_mem b hi, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩⟩
  have band B (hB : B ∈ t) : B.band ⊆ Ico x (x + logPeriod p) := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB; exact hx i hi
  have high B (hB : B ∈ t) : B.h = a := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB; rfl
  have disj : (t : Set FreqBox).PairwiseDisjoint FreqBox.band := by
    intro B hB C hC ne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hC
    rcases h hi hj (ne ∘ congrArg b) with hd | ⟨he, _⟩
    · exact hd
    · obtain ⟨ex, ey⟩ := FreqBox.band_eq.mp (show (b i).band = (b j).band from he)
      exact (ne (FreqBox.ext ex ey rfl)).elim
  have act B (hB : B ∈ t) : B.Active p w := by rwa [FreqBox.Active, high B hB]
  have rowsIndep := T.indep_tests hd t id (fun _ => .all) act <| by
    intro B hB u hs hn
    exact .period x id (band _ hB) (fun _ hi => band _ (hs hi))
      (fun _ hi => (high _ (hs hi)).trans (high _ hB).symm)
      (fun _ hi => disj hB (hs hi) (ne_of_mem_of_not_mem hi hn).symm)
      (fun _ hi _ hj => disj (hs hi) (hs hj))
  rw [← rows]
  change (t.biUnion r).SupIndep (fun i =>
    toDual (d.spec (T.cut w ((b i).pole (.single F (g i))))))
  refine Finset.SupIndep.biUnion (rowsIndep.mono ?_) ?_
  · intro B _
    refine Finset.sup_le fun i hi => ?_
    obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hi
    exact T.spec_cut_antitone d w ((b i).pole_nonneg _) ((b i).pole_le_all _)
  · intro B hB
    have inj : InjOn g (r B) := by
      intro i hi j hj e
      obtain ⟨hi, ei⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj, ej⟩ := Finset.mem_filter.mp hj
      by_contra hij
      have dd : Disjoint (b i).band (b j).band :=
        (h hi hj hij).resolve_right (fun he => he.2 e)
      rw [ei, ej] at dd
      exact B.band_nonempty.ne_empty (by simpa using dd)
    have ok := T.indep_tests hd (r B) (fun _ => B)
      (fun i => .single F (g i)) (fun _ _ => act B hB)
      (fun i hi _ hs hn => .colors F hu _ _ (fun _ hj =>
        inj.ne hi (hs hj) (ne_of_mem_of_not_mem hj hn).symm) (inj.mono hs))
    refine ok.mono fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
