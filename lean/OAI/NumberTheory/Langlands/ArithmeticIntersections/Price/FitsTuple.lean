module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots.SlotLattice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# A tuple of scalar slot inputs occupying disjoint leg supports

Mass bound by the tuple's width. The supports need only be disjoint a.e.,
expressed as vanishing intersection mass.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type*} [Fintype ι]

structure FitsTuple (w : ℝ) (a : ι → Profile G) : Prop where
  pair {i j} : i ≠ j → (a i ⊓ a j).mass = 0
  mass : ∑ i, (a i).mass ≤ w

namespace FitsTuple

variable {w : ℝ} {a : ι → Profile G}

lemma of_disjoint (hd : Pairwise fun i j => Disjoint (a i) (a j))
    (hm : ∑ i, (a i).mass ≤ w) : FitsTuple w a where
  mass := hm
  pair hij := by rw [(hd hij).eq_bot]; exact Profile.mass_zero

lemma mono (ha : FitsTuple w a) {b : ι → Profile G} (hb : b ≤ a) : FitsTuple w b where
  pair {i j} hij :=
    le_antisymm ((Profile.mass_le_mass (inf_le_inf (hb i) (hb j))).trans (ha.pair hij).le)
      (Profile.mass_nonneg _)
  mass := (Finset.sum_le_sum (fun i _ => Profile.mass_le_mass (hb i))).trans ha.mass

lemma sum_mass (ha : FitsTuple w a) (s : Finset ι) : (∑ i ∈ s, a i).mass ≤ w := by
  rw [Profile.mass_sum]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (s.subset_univ)
    (fun _ _ _ => Profile.mass_nonneg _)).trans ha.mass

lemma single_mass (ha : FitsTuple w a) (i : ι) : (a i).mass ≤ w := by
  simpa using ha.sum_mass {i}

lemma sum_add_mass (ha : FitsTuple w a) {s : Finset ι} {i} (hi : i ∉ s) :
    ((∑ j ∈ s, a j) + a i).mass ≤ w := by
  classical
  rw [add_comm, ← Finset.sum_insert hi]
  exact ha.sum_mass _

lemma null_add {x y z : Profile G} (hx : (x ⊓ z).mass = 0) (hy : (y ⊓ z).mass = 0) :
    ((x + y) ⊓ z).mass = 0 := by
  have h : (x + y) ⊓ z ≤ (x ⊓ z) + (y ⊓ z) := by
    intro t
    change min (x t + y t) (z t) ≤ min (x t) (z t) + min (y t) (z t)
    rw [← min_add_add_right, ← min_add_add_left]
    exact le_min
      (le_min (min_le_left ..) ((min_le_right ..).trans (le_add_of_nonneg_left (x.nonneg _))))
      ((min_le_right ..).trans (le_add_of_nonneg_right (le_min (y.nonneg _) (z.nonneg _))))
  have h' := Profile.mass_le_mass h
  rw [Profile.mass_add, hx, hy, add_zero] at h'
  exact le_antisymm h' (Profile.mass_nonneg _)

omit [Fintype ι] in
lemma null_sum (s : Finset ι) (a : ι → Profile G) (z : Profile G)
    (h : ∀ i ∈ s, (a i ⊓ z).mass = 0) : ((∑ i ∈ s, a i) ⊓ z).mass = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, inf_eq_left.mpr (show (0 : Profile G) ≤ z from bot_le)]
    exact Profile.mass_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact null_add (h _ (Finset.mem_insert_self ..))
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

lemma pair_sum (ha : FitsTuple w a) {s : Finset ι} {i} (hi : i ∉ s) :
    ((∑ j ∈ s, a j) ⊓ a i).mass = 0 :=
  null_sum _ _ _ fun _ hj => ha.pair (ne_of_mem_of_not_mem hj hi)

lemma pair_sum_sum (ha : FitsTuple w a) {s t : Finset ι} (hd : Disjoint s t) :
    ((∑ j ∈ s, a j) ⊓ ∑ j ∈ t, a j).mass = 0 := by
  refine null_sum _ _ _ fun i hi => ?_
  rw [inf_comm]
  exact ha.pair_sum (Finset.disjoint_left.mp hd hi)

end FitsTuple

end General

namespace FitsTuple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type*} [Fintype ι]
  {R : Arith} {X : R.Bundle} {P : Profile G → X.Cut}
  {r w : ℝ} {a : ι → Profile G}

lemma slot_sum (ha : FitsTuple w a) (h : IsSlots X r w P) (s : Finset ι) :
    P (∑ i ∈ s, a i) = s.sup (fun i => P (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sup_empty, h.slot_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, add_comm, h.slot_add (ha.pair_sum hi), ih, Finset.sup_insert,
      sup_comm]

lemma slot_disjoint (ha : FitsTuple w a) (h : IsSlots X r w P)
    {s : Finset ι} {i} (hi : i ∉ s) :
    Disjoint (s.sup (fun j => P (a j))) (P (a i)) := by
  rw [← ha.slot_sum h]
  exact h.slot_disjoint (ha.pair_sum hi) (ha.sum_add_mass hi)

variable [R.Coherent]

lemma slot_iSup (ha : FitsTuple w a) (h : IsSlots X r w P) :
    P (∑ i, a i) = ⨆ i, P (a i) := by
  rw [ha.slot_sum h, Finset.sup_eq_iSup]
  simp

lemma indep (ha : FitsTuple w a) (h : IsSlots X r w P) :
    iSupIndep (fun i => P (a i)) := by
  classical
  intro i
  simpa [Finset.sup_eq_iSup] using
    (ha.slot_disjoint h (Finset.notMem_erase i Finset.univ)).symm

end FitsTuple

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
