module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Dock

/-!
# A fan of disjoint pins
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad

section

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

variable {ι : Type}

/-- Nonnegative disjoint pins. -/
structure Fan (p : ι → P) : Prop where
  nonneg (i) : 0 ≤ p i
  disj : Pairwise (fun i j => Apart (p i) (p j))

namespace Fan

variable {p : ι → P} (hp : Fan p)

include hp

variable [IsOrderedAddMonoid P]

omit [Module ℝ P] in
lemma apart {i} {s : Finset ι} (hi : i ∉ s) : Apart (p i) (∑ j ∈ s, p j) :=
  Apart.sum (hp.nonneg _) (fun _ hj => hp.disj (ne_of_mem_of_not_mem hj hi).symm)

lemma smul [PosSMulMono ℝ P] {t : ℝ} (ht : 0 ≤ t) : Fan (fun i => t • p i) where
  nonneg i := smul_nonneg ht (hp.nonneg i)
  disj _ _ h := (((hp.disj h).symm.smul ht).symm.smul ht)

variable [Fintype ι]

omit [Module ℝ P] in
lemma nn : 0 ≤ ∑ i, p i := Finset.sum_nonneg (fun _ _ => hp.nonneg _)

omit [Module ℝ P] in
lemma le (i) : p i ≤ ∑ j, p j :=
  Finset.single_le_sum (fun j _ => hp.nonneg j) (Finset.mem_univ i)

end Fan

end

namespace Dock

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

variable [IsOrderedAddMonoid P]
variable {A : Chart P} {w : Widths} {E : Point}
variable {G : Type} [AddCommGroup G] [Module E.R G]
variable {W : Cost P → Submodule E.R G} {c : ℝ} (H : Dock A w E W c)

include H

variable {x : ℕ} {d : Cost P}
variable {ι : Type} {p : ι → P}

/-- Pull back joint unary reads. -/
lemma gather (hp : Fan p) (s : Finset ι) {z : G} (hz : z ∈ W d)
    (h : ∀ i, z ∈ W (d - poi x (p i))) :
    z ∈ W (d - poi x (∑ i ∈ s, p i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, ← H.inf (hp.apart hi)]
    exact ⟨h _, ih⟩

lemma assemble [Fintype ι] (hp : Fan p)
    (hw : A.width (∑ i, p i) ≤ A.wide w (.inl x) d)
    {z : ι → G} (hz : ∀ i, z i ∈ W d) :
    ∃ u ∈ W d, ∀ i, z i - u ∈ W (d - poi x (p i)) := by
  classical
  let q i := ∑ j ∈ Finset.univ.erase i, p j
  have dis (i) : Apart (q i) (p i) := (hp.apart (Finset.notMem_erase i _)).symm
  have width (i) : A.width (q i + p i) ≤ A.wide w (.inl x) d := by
    rwa [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  choose u hu v hv he using fun i =>
    Submodule.mem_sup.mp ((H.sup (dis i) (width i)).ge (hz i))
  refine ⟨∑ i, u i, sum_mem (fun i _ => H.cut (dis i).fst (hu i)), fun i => ?_⟩
  rw [← he, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_add_left_eq_sub]
  refine sub_mem (hv i) (sum_mem ?_)
  intro j hj
  have hpq : p i ≤ q j :=
    Finset.single_le_sum (fun k _ => hp.nonneg k)
      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ _⟩)
  exact H.mono (sub_le_sub_left (poi_le_poi.mpr hpq) _) (hu j)

end Dock

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
