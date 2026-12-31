module

public import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Complemented cuts

Here we show that complementedness is preserved under increasing and
decreasing limits. Used in the proof of Gaussian search with multiple
axes.
-/

public section

namespace OAI.Combinatorics.Langlands

open NumberTheory.Langlands
open Filter Topology RankMetric

section

variable {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
  {a b x y z : L}

lemma isComplemented_left (d : Disjoint a b) (h : IsComplemented (a ⊔ b)) :
    IsComplemented a := by
  obtain ⟨c, hc⟩ := h
  exact ⟨_, d.isCompl_sup_right_of_isCompl_sup_left hc⟩

-- In a direct sum, restrict each summand to a complemented part.
lemma isComplemented_replace (d : Disjoint a b) (h : IsComplemented (a ⊔ b))
    (le : x ≤ b) (i : IsComplemented x) : IsComplemented (a ⊔ x) := by
  obtain ⟨x', h'⟩ := i
  let y := x' ⊓ b
  have e : x ⊔ y = b := by
    rw [← sup_inf_assoc_of_le _ le, h'.sup_eq_top, top_inf_eq]
  rw [← e] at d h
  rw [← sup_assoc] at h
  exact isComplemented_left
    ((h'.disjoint.mono_right inf_le_left).disjoint_sup_left_of_disjoint_sup_right d) h

lemma isComplemented_paste (d : Disjoint a b) (h : IsComplemented (a ⊔ b))
    (hx : x ≤ a) (hy : y ≤ b) (ix : IsComplemented x) (iy : IsComplemented y) :
    IsComplemented (x ⊔ y) := by
  rw [sup_comm] at h
  refine isComplemented_replace (d.mono_left hx) ?_ hy iy
  rw [sup_comm]
  exact isComplemented_replace d.symm h hx ix

lemma adjust_isCompl (le : a ≤ b) (h : IsCompl a x) (g : IsCompl b y) :
    IsCompl b ((a ⊔ y) ⊓ x) := by
  constructor
  · rw [disjoint_iff, ← inf_assoc, inf_comm b (a ⊔ y), sup_inf_assoc_of_le _ le,
      g.symm.inf_eq_bot, sup_bot_eq, h.inf_eq_bot]
  · have : y ≤ b ⊔ ((a ⊔ y) ⊓ x) := by
      refine le_trans ?_ (sup_le_sup le le_rfl)
      rw [inf_comm (a ⊔ y), ← sup_inf_assoc_of_le _ le_sup_left, h.sup_eq_top, top_inf_eq]
      exact le_sup_right
    rw [codisjoint_iff]
    exact top_unique (g.sup_eq_top.ge.trans (sup_le le_sup_left this))

end

variable {L : Type*} [CompleteLattice L] [Ranked L] [RankCC L]

lemma isComplemented_iSup_nat {x : ℕ → L} (m : Monotone x) (h : ∀ n, IsComplemented (x n)) :
    IsComplemented (⨆ n, x n) := by
  choose c hc using h
  let y : ℕ → L := Nat.rec (c 0) fun n y => (x n ⊔ c (n+1)) ⊓ y
  have my : Antitone y := antitone_nat_of_succ_le (fun _ => inf_le_right)
  have g (n) : IsCompl (x n) (y n) := by
    induction n with
    | zero => exact hc 0
    | succ n ih => exact adjust_isCompl (m (Nat.le_succ n)) ih (hc _)
  let := Ranked.metricSpace L
  have tx := tendsto_atTop_iSup m
  have ty := tendsto_atTop_iInf my
  refine ⟨⨅ n, y n, ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩⟩
  · refine tendsto_nhds_unique (tx.inf_nhds ty) ?_
    simp_rw [fun n => (g n).inf_eq_bot]
    exact tendsto_const_nhds
  · refine tendsto_nhds_unique (tx.sup_nhds ty) ?_
    simp_rw [fun n => (g n).sup_eq_top]
    exact tendsto_const_nhds

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι]

lemma isComplemented_iSup {x : ι → L} (m : Monotone x) (h : ∀ i, IsComplemented (x i)) :
    IsComplemented (⨆ i, x i) := by
  cases isEmpty_or_nonempty ι
  · rw [iSup_of_empty]
    exact isComplemented_bot
  let := Ranked.metricSpace L
  have : NeBot (comap x (𝓝 (⨆ i, x i))) :=
    NeBot.mono inferInstance (tendsto_atTop_iSup m).le_comap
  obtain ⟨f, hf⟩ := exists_seq_tendsto (comap x (𝓝 (⨆ i, x i)))
  choose u hu using fun i j : ι => IsDirected.directed (r := (· ≤ ·)) i j
  let g : ℕ → ι := Nat.rec (f 0) fun n i => u i (f (n+1))
  have mg : Monotone g := monotone_nat_of_le_succ (fun _ => (hu _ _).1)
  have hfg : f ≤ g := by rintro (_|_); exact le_rfl; exact (hu _ _).2
  have : ⨆ i, x i = (⨆ n, x (g n)) :=
    le_antisymm (le_of_tendsto' (tendsto_comap_iff.mp hf)
      (fun n => le_iSup_of_le n (m (hfg n)))) (iSup_le (fun n => le_iSup x _))
  rw [this]
  exact isComplemented_iSup_nat (m.comp mg) (fun _ => h _)

lemma isComplemented_iInf {x : ι → L} (m : Antitone x) (h : ∀ i, IsComplemented (x i)) :
    IsComplemented (⨅ i, x i) := by
  have hd (i) : IsComplemented (OrderDual.toDual (x i)) :=
    let ⟨_, he⟩ := h i; ⟨_, he.dual⟩
  obtain ⟨y, hy⟩ := isComplemented_iSup (x := fun i => OrderDual.toDual (x i)) m hd
  exact ⟨_, hy.ofDual⟩

end OAI.Combinatorics.Langlands
